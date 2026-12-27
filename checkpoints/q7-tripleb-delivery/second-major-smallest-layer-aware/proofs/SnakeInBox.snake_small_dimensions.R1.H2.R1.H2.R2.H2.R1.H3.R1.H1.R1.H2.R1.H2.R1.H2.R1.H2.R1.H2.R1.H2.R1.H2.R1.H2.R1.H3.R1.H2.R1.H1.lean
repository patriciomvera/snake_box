import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x105e04262)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2b3)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13a66d280)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2444688b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x11e635270)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b435865) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14a8e4)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x110e1a432)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x148e8a512)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x12de54278)) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39867) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1706d929e)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(start h 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 27 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 35 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 54 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1338b6)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0xf61ac1d82b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x141e7c284)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x125e44274)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1656c3298)) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722c454889) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x116e2626c)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14785e)) (leaf 0x1e23a473869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1346614c0)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b83f) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x154878)) (leaf 0x6d05a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0xffdf83ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 33 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 29 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 37 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 44 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10960b414)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x141852)) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12263d272)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b43284d) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1616bb296)) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x113e2043e)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14ce92522)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d88b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13e84c)) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43b839) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x152874)) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac5388f) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 25 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 32 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 28 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10e615266)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x145683504)) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4c897) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x129e4c276)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1696cb594)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x11a62d26e)) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433849) (leaf 0x1f63ac6d8cb))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1576a7290)) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f891) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13766727e)) (leaf 0x1f23646b859)) (.fork (leaf 0x15224444809) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x1568fc)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4568a9) (leaf 0x102dfe3fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 34 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 30 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 47 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 61 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x107607262)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2bb)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x139842)) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x15eeb6294)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ca2b452825) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x111e1c436)) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31847) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x149e8c516)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12fe5827a)) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc33837) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x173ee02a0)) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 24 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(start h 5 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 49 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 27 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 36 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10d613266)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x142e7e4fa)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13b8c6)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x14d86a)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11862926c)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1546a128e)) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x13f8ce)) (leaf 0x1c23646b899)) (.fork (leaf 0x14624c41803) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15587a)) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578ad) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 26 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 29 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10a60d418)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2781f) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x13ee76282)) (leaf 0x2023846c8d1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x13a8c4)) (leaf 0x1a23346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1626bd578)) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2bc53827) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x11562326a)) (leaf 0x1ae324638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1468dc)) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13365f4bc)) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x153876)) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0xfedf63ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 25 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 40 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 50 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 28 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x10fe18268)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x146685508)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12be50278)) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d432855) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x16ced229c)) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc5582b) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11c63126e)) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1f63cc758e3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15a6ad292)) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c22844f821) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13866927e)) (leaf 0x1f63746d89b)) (.fork (leaf 0x11e23445883) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x1578fe)) (leaf 0x14620c11803)) (.fork (leaf 0x1622b448831) (leaf 0x103e003fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 35 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 53 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 30 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 48 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 38 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x106605262)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2b7)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11f637270)) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15e6b5294)) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x11161b434)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x14968b514)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1722644b889) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13d8ca)) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc39867) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1508f0)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 24 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(start h 3 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 49 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 27 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 43 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x10ce12266)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431843) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14267d4f8)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16228448889) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x126e46274)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x165ec4298)) (leaf 0x1de33c5786f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11762744c)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x15369f28e)) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x134e624c2)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1816fb2a8)) (leaf 0x73066)) (.fork (leaf 0x1822c4578ad) (leaf 0x130830))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 26 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 33 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 51 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 29 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 37 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 59 6 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x109e0c416)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13de74282)) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x12363f272)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1da1b42682d) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x161ebc576)) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x114621440)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14d693524)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x132e5e27c)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a6ed2a4)) (leaf 0x5602c)) (.fork (leaf 0x1de2bc5388f) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 25 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 28 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x134838)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19431825) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x145e84506)) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13c848)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc2a835) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14e8ec)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62bc558a3) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11b62f26e)) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x149862)) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x137e6827e)) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x188f0a2ac)) (leaf 0x11620c05803)) (.fork (leaf 0x1622b454831) (leaf 0x1035ff3fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 30 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 38 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x108e0a264)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2bf)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13be70280)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15e27c4888f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12163b272)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x14b866)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11361f26a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc34867) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x14c69128a)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x130e5a27a)) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x176ee62a2)) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 25 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(start h 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 28 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 44 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 56 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10de14266)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31823) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x144e82286)) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2644a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x128e4a276)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439855) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x168eca592)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13783e)) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21a433849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1488e0)) (leaf 0x1e23a472869)) (.fork (leaf 0x1c22844f899) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x136e6627e)) (leaf 0x1b235c64859)) (.fork (leaf 0x18628c41803) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x1857032aa)) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc54831) (leaf 0x1025fd3f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 26 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 34 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 60 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10ae0e41a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1428d4)) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224447889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x125643274)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14c8e8)) (leaf 0x1de3ac738af)) (.fork (leaf 0x1622a453889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13683c)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15069928c)) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4d897) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x133e604be)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x17def42a6)) (leaf 0x6704e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0xff5f73ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 33 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 37 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x110619430)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1448d8)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12ce52278)) (leaf 0x1a233c66891)) (.fork (leaf 0x1ea1d432855) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x14f8ee)) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1388c0)) (leaf 0x1d236464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15b6af292)) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x140850)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x18c7112ae)) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 48 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x105e04406)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2b5)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13a66d4d8)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11ee36270)) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15deb4294)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x11161b268)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x14968b288)) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13d84a)) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39837) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x150870)) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(start h 2 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 49 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 27 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 43 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10c611266)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x14267d284)) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224446889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x126645274)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1656c3584)) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22c454889) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11762726c)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1478de)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x134e6227c)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x12622c41803) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x1548f8)) (leaf 0x72064)) (.fork (leaf 0x1622bc568a9) (leaf 0x1005f93f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 26 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 33 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 51 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 37 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x109e0c264)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1418d2)) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x122e3e272)) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x161ebc296)) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11462126a)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14d69328a)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13e8cc)) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1528f4)) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac4782f) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 25 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 32 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 50 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x10e615428)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x145e84286)) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4c897) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12a64d276)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x14e86c)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11ae2e26e)) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x157ea8290)) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1376674cc)) (leaf 0x1b235c4c859)) (.fork (leaf 0x19224444809) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1887092ac)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 42 6 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 34 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 30 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 47 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 61 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1328b4)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2bd)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13b66f4dc)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1398c2)) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x15eeb656a)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1358ba)) (leaf 0x1a631461883)) (.fork (leaf 0xd219c31827) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14585a)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13065927a)) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1518f2)) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(start h 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 36 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 56 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10d613424)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31843) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x143856)) (leaf 0x1d639c71863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x128649276)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x168eca29a)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15e2b45588b) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x118e2a26c)) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x148860)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1822844f899) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x13666527e)) (leaf 0x1c23646b859)) (.fork (leaf 0x18624c41803) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x184f022aa)) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc56831) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 34 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 38 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 60 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10ae0e264)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842c821) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13f677282)) (leaf 0x1d639c728e3)) (.fork (leaf 0x12223c46889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x124e42274)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x14c868)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc53827) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x115623444)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x14fe9828c)) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x133e6027c)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1538f6)) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 33 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 28 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x110619268)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x144858)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12c651278)) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1942a835) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x14f86e)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5588b) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x138840)) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15aeae292)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1386694d0)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13623445883) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x18bf102ae)) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 48 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x106e06262)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2b9)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13ae6e4da)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11fe38270)) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x15e6b5568)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x111e1c268)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x149e8c288)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12f65727a)) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39837) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1736df2a0)) (leaf 0x2023f460881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 24 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(start h 4 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 49 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 27 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 36 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 55 6 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x10ce12422)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe619431823) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x142e7e284)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13b846)) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x165ec4586)) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x117e2826c)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x153ea028e)) (leaf 0x1d239c64869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13f84e)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18622c41803) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x181efc2a8)) (leaf 0x79072)) (.fork (leaf 0x1622bc56891) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 26 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 51 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 29 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 59 7 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10a60d264)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc217c2781f) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13e675282)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13a844)) (leaf 0x1d636c6584b)) (.fork (leaf 0xde1ac3384f) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x1626bd296)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x114e2226a)) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de33c5788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14685c)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13365f27c)) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3983b) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17aeee2a4)) (leaf 0x5b036)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 25 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 50 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 28 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1348b8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca19431825) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x146685286)) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4b893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x13c8c8)) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x16c6d129c)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62ec578ab) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11be3026e)) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432829) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1498e2)) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1822844f821) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x137e684ce)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19226444809) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x15787e)) (leaf 0x12620c09803)) (.fork (leaf 0x1822c456891) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 42 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 53 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 30 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 38 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x10960b264)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x63e)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13be704de)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x121e3c272)) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1942682d) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14b8e6)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x113e2026a)) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14ce9228a)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13165b27a)) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1776e72a2)) (leaf 0x87)) (.fork (leaf 0x1de2c4578a7) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 25 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(finish h)⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10de14426)) (leaf 0x1722d44c839)) (.fork (leaf 0x1c61cc33863) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x145683286)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x16e2644b893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12964b276)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x1696cb29a)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2b45582b) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1378be)) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433829) (leaf 0x1a233c668cb))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x156ea6290)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4c821) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x136e664ca)) (leaf 0x1f23646b899)) (.fork (leaf 0x13224444809) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x15687c)) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 34 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 47 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 61 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x133836)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x14167b284)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16224447889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x125643484)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x164ec2298)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d22a453889) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1368bc)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x150e9a28c)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13466127c)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e6f52a6)) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 33 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 51 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x110e1a268)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x148e8a288)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae27c4b817) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12d653278)) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d432835) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x16fed829e)) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x11de34270)) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14a864)) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1408d0)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2444688b) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18ff1862e)) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 35 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 54 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e62566c96b159a25b25d2c9dd17492eae31f82a49753106c2eb4ba784460a7a568cad113cd2e9656889e49747155c2aa85f2974315342f24b9f86ca19541b34b9d833e115c2f14b8d8b662e325cdc3e507bd2e6633c8582972f0f941f485f2972b266c133899c9727274415e89d2972312cc32b84b0971f13bc2f94ad193c22b444f14b8d872e10425c5c5d902222dd25c4c10702a12e1e1eb866507b12e1625c84bb0be52e0e23685e497032a3c55c4b7f8baa0f0c33283c096fb090431b824296f72aac55c4b798bba12ac33784a896ef054c2ec4b75829e17625b9c0c10712178a5b8c0610682175a5b7c1590bb12db615085e696d706dc0d98ab296d3178c11e8245148e098c55b4b4d83762d3254fc4dd153e138a5b3c5d902c6041c0aa4b65957e0df41d8837a96c703f40ac4b6188ca13725afc1590c5a054a5aec4e50cda138a5adc437087217ca5acc4ad0cd612c25abc5d100ae058c0444b55897a12dc55c4b538bb20b6408a80e1029d2d4628185090be52d3e16685b70bad2d360dc8ab296970f8433183da96930b241658416968f027c0508ab6968b12bc2ee4b438ba2083c028808496831744107805b01092cfe0fd81f915652cf60ee81e3156d2cee4ff8a0e95f72bec44a4b3995f6224a59bcafb11212cd657d888e96672bec4464af595ea1eba598caf50f592cbe57a87aa965b2bd43d44b2b95ea1e9a573cae70f412ca6573879e964f2b9c3ce4b2595ce1e6a591cae70f312b6656c878296432b643c04b1f95b21dfa58ecad90ef92c6e56c877a96332b943904b1795ca1c7a58acae50e392c4e572871a96232bc437f4aeb95d61bba587caeb0dd92bb657686e095c32bb436f4af78da22bdc57086c2961b2bdc35f4b0b88d2151a584c3e10cae0f7a583c38d07bd2c161f1838107912c0e1b883730be52c062f184550ab214f251fca3f15652bfe04c85d295fb229c23688a895f72224560888a95bb175c0c3839708252b5e028804e945f176c0e68a2f03a92b663bb8abf0ef12b9e3ca879715c70e641cd85d7018a179256fc7850c321e1a56dc7b10f662ba606b83af0ba92bd63d18ac70f492bbe3a580910e992be657c875d0e961d345778af915e62b943ae8af50e221c843998af90ebe1cec3a24aef8e4a184c3934af58e9a1d2c383860b0e112be657c8af515ca1c8c579871515de1c1457586f515d22b6c56f8ae315ce2b6456b8a0d14161a1256bcad70d252b6656c86a095cf2b9c3554ae395c61ae256fcadf0d912b6e56d86d895d32ba43734af595ca2bcc5788aeb15da1cdc39c87250e4e1c8438887130e0e1c2438086ef0dc22bd45708add0d821b0c35e86b114ea1aba57ac6d10d961b3404b8af495f31cec3a44af795ee1ab455d86ae95ef2b743584af586b6174a572c717158a1c62579caf115de1c0a578caf115e62b945708add0da61b5436686c10d861af43588a730d5d2bce57686e295e32bac3784aef95de2bb457486e495df2bac3794aed8db62b0c36e4aeb8dd22af43754ae995b62b9436b4adb95be2b6c3634adf95c62b7c35b4ae395ce2b8c3544ae795ce2ba45058a090d052ba656b869095cf2b6434f4ae595b62b843624adb95be2b6c35a4adf95c62b7c3534ae395c62b945048a070d012b9656b868e95c72b6434e4ae195b62b743594adb95be2b6c3524adf95be2b845038a050cfd2b8656b868c95bf2b6434d4add95b61a8c56e8adf1406280433d4adf95ae1a2256ecad90d2d2b6e56d8add140a280c33e4add95ae1a2a56dc69915b3173434a4ad78b921a1a56ac0090ca2002a569c0090c9e002a568c0090c9a002a567c0090c96002a566c0090c82002a565c0090c62002a564c0050c06001a563c0050c02001a562c0050bfe001a561c0050bfa001a560c0010bf6000a55fc0010bf2000a55ec0010bee000a55dc0010bea000a55cc5cf0b9617ba55bc5cd0b9217b255ac5cb0b9e17aa559c5c90b9a17a2558c00b0b8e0022557c5b900152ab628c800a955711f40034aa988f6001a553c479000d2a9623b8006954711d40034aa188e6001a54fc471000d2a7623780069537112c0014a998892000a54bc3a3000d2a561d0800695270e7c0034a91873a001a547c34b000d2a361a4800695170d1c0034a89868a001a543c343000d2a16194800695070c9c0034a81864a001a53fc323000d29f6190800694f70c7c0034a79863a001a53bc31b000d29d617d800294e70be40014a71800e0bdc0024a6f800e0bd40024a6d800e0bcc0024a6b800e0bc40024a69800e0bbc0024a6780060bb40004a6580060bac0004a6380060ba40004a6180060b9c0004a5f80060b940004a5d80060b8c0004a5b85c2002252cc2d10011295e10d800894ab06c40024a53835e0012528c1ad0009293e0d58004949b06340004a4b83160002524c1890011291e0668004948b032c0024a4381920012520c0c7000928fe0578000947b02b40004a3b80d2001251cc067000928de0328004946b018c0024a3380960012518c049000928be0238004945b01140024a2b804e0002514c0250001289e0028023000d28960028021000d288e002801f000d2886002801d000d287e002801b000d28760028019000d286e00080170005286600080150005285e00080130005285600080110005284e000800f00052846000800d0005) (ReplayFast.packedGroup 6 0x30444414b35966a2cbc6178872965f30444404b2d965a2cbc58f878d164d2cb656d87b8980b30145968b25163a1e2a602cadb0f6d2c4e5898c0515fa2c3c5708b0d18252a6e28b85d3043214542ee4a9995322a6a5f4c2c9059a2fa42f24ce395821234231844c99c3176406a8af698070f8c6014cdf957a01ac02f804e976f179c1588bb696fb178c1328b7c96f32de42ee4b05960a175256ec17d15b92d8e2ec816316c533762ec8bbd0c3e055266dc5e7054e18b41504b919722177266cc2a50bcd335e14e85e699ab0a9c2f34cd384a61792668c4190bad333e20a85d6999b105c2eb4ccb8826175a664c3cb0ba9331e10085de998b2b042264cc38a921792660c5510bc932fe2a585e4997b151c2f24cbb8a9e179265cc4a90bb92b4e56982de996f02242e84cb5958a0d32659cac1031d32c625185da995f12842ed4b5996b21772656c4b30bb932ae25685dc995308f42f14ca7957e02c2652c1ff0bbd328e10185de994308142ef4c9f840e177a64ecac70749326e04585d0993302142e84c97810e174264ac1cd0bb5324e55d80289923072c2ed4c8f89fa1782646c2450bc5322e11d85e2991308fc2f14c878486178a642c2550bc9320e12e85e49903096c2f24c7f84b2179263ec0f30ba931ee07885d498f32b0c0264c77957e0dea63ac1350bad31ce0ec85dc98e307542ed4c6f83a6176a636c1cf0bb531ae29e85e298d30f1c2ea4c6787921752632c3c30ba9318e29f85e298c3126c2ed4c5f893e176a62ec5a90bcd316e29c85e298b30a7c2f34c5782aa176262ac1570bb12d7e5af85d898a70d942e94c51957a0caa627c35f0ba531361b085d298970d8c2e94c4984d209b42f84c178baa0eb42c683c694a7178c2c88a5317b92bae01c80370bb60c1c2ea4b1f963e2bac3b5876d0ec61d8439d85d1014e174c3a587510e7e305c3928727187b0d542f04aeb95d61d2c61e85d10e761cfc60b872500e21c9a623c93b179624f2622c0ef0ba9310e3f283eb0fcd310604d85d2960f0f8c5834a9196962a441f38ab89827304c3674aeb95d61d525c9cb9313ad30fe5c989d4987b2bac3ab4afd95fa1bea602cc050e1528ce2ed80331466073a61dc49d0bb530de4dd89bd186e0a642f24c398242186c0914c379376167c4de4c3591fa079447f4c33906a109c41b4a4f8bb6073452781ce98632b2455b4c2f90de30644364c2d9086211441a8837105218bc4104c2b91fa12fc47f4c298822175a613c1d10bb530962e880850c1a020a611c5db03aa18140e84c218bc6066c15d823c983f17440458605011130762f1819b056208f260dc48b0606126a60cc4430bb206040c385d7088e174a57bc5d902ce2ef2577c5d902ce0544572c117022a2aca579c33d06bd2bc61cb83d695f303545de4b178412177a58cc315062e076c2ee4ad984ae1792573cabb05f92bd61dd83b515692dce05f8b730ba92b7e47e81ed11fd305660a8adf15ea2b9c590879315b22c6458b8af915e22bcc57287730ec21dd4392873b15de1c943b086f700f61742577c6ff0e262bbc39387250ec61d843838709011e0d5c2e94aef8e421c3c38f87350e8a2bbc3ac4b17962e1cbc39d874296331cec58c87450eb62be43ba4adf95b61ef260ac7d10f9e30543df8adf0f813056590878f16522cc4576cadb0f752c865908aed15d61d6c60a8b190e8d2bb63b88aeb0eaa1d2c3a6876f0ec618543b04aeb982a1cec3a14c17962a1caa60acb15162e1cc258acb15182a305c5758aed18262bda60bcafd0df93056602870c9827304c2e986cd062e1b2a609c6cb17a21b32608c87b159621f2607c8b5159222da606c5e11186125c4624b118bc2258c28689609817302c58885e3136a164c4d94c0b8bb6302c58885e3136616544da4c0b8baa26cc14a89b4962326cc5eb89b497272e4c4e98a5313a12e4e5c985e2981327bc56989f095ab27dc56a89f896332c5c39a8b19180a2bcc3884b17962e302457e8b10981330143874afd8dee174402c86f895b71ec456d85d9077e1eca603cc071152229c57e81a90bc9301e2ee88a708d622a2602c70716e21c22601c38d07b92ffe2608bfe9803165c2c3858297ff131455c4bfd8b16160a5fdc4810b12160a5fcc1f5097e176a542c3db15222a1455c4bf78ba62a2c547836095230f5c54883da97eb07dc0f78ab697e711141c883d697e3294c2f14bef8546179a5f6c5210a462ad25f5c3c50ba92ba657483b30bb1294e2d582b70bcd28be2ed81d5145e178c122823d14a6291c55b4be988d2139a5f3cb47156e00c40464be584c6099455b4be380e601d45594be1846608c45594bdf8992134455c4a878ba60d8c543835e97bb14ec2f14b7b89ce2dec26e4bdb82722ada5ecc99b0aba26725ebc2910b1e176a5bec0b916f92f562ec8183019e2d7a5e9c5050a1e17ca5e8c043063217725e7c48315692e4e5c985de979b0f7c32a83dc979713cc2768ab8979314a42938ab4978f121424d4bc58fd620025e1c835027620da5e0c4e70cb213825bcc4690b462de25dfc4e70cb6139254dc44f15362ae419a84dc977b05442ec4bbb8726151a567c9c3159e27125dcc62902a12dee5458b7a976f088c1534bb5933626742b3856915712ece04e85d29763142c5ae4baf875a160a5b8cb71067e174a5d6c91b124d2e661d685a10902)) (q (ReplayFast.packedGroup 6 0x36f62f1838508a62f726a9c34f06a22ad26b1c5d507ce0eb46b14b65956a2f241ca8b649aa335442eb4a81954e2a742734a7b94f62a046264a799a3e323a53aca7514e6313a629cc5314f2313a550caa11aa531762f385b118b936ee23485529b6f164c6db4db98baa16441c38b7e9b6f2f5c2f14db5832a36c26d9c5dd0b420c5465c4da58baa0eb46d24db1834a32ca6d7c5890bc536b65508cbc9b570db41b585f29b5317640b380d516ed2c261f1838b161132be6578cb09b4f079c55b4da58baa0f8c1c08b050ca633226b5c5d902f635aa545c3e3157135a626e8d6909ce2a2c55c4da387ca0f6a6c3c0571b0d36864c8899e9b3f20d421488369b3b0a2c6cdc2b915a52ca639d8b2896272bac64c4ad595aa2bac5894d9991b623c26cbc7e507ea1f9a6cac99b0aea2672516ccb7145a3262640c7e501ee1f9a6afcd5f0bb92a5e1c68cbb152e0f7a56cc5e515b218e46404d93930626426c8c42b157130e602981431871363e6b08c689aeb2bc41cb8d749b1b1f941f787e69b17202c4094a958bae0e2c1ef8a95175136262eb838b19a22a541ef4d87817a047a6c2c835085620da6adc179030a356a6c1c16d02ce17542c68b049b03040c0828ab2968b1774655866916892e662c68b989aff1f941f687e6973b225c5ce88989afb255c69089589ab709846ad4d7b89ce2a2c26e4d7982d6057c2f84c5d8cf231726bbc3970b3a2bc46baca7b07bd35be20f8d6e995f194c6574d73862a174a69cc5d7084234e26b8c7630ec202a40558ab69adf10942f94d6d9266250a542ca6d14d229f45424d3b912e34ec44c4d6b81ba2dd253bc1a7196529fe53f8a77189935a62ee845b09ce2a9c6564b8b82fa2e2a6b3c5dd16aa2ae422d8cac9acb0c142c683e71ac7305c6b0c65d17d5357e234859b1959357658b8ab697ab2f542ec4d5b84be17c25eac16717a935662118ab89aaf0e9c1d58ab49aab204c4144d53955613925bcc31516f12e062e9833d09c62a7c5c08c529aa3108c19a8ccc9a9f174c28985d3067a0c546274d4d8bb22dd430e8c569a970c045734d498bae0e2c2108cd09a8f179c0838d45856a31626a1c3ad077a2bdc2ea4d41861a0f6c5408c4a9a7f17640af817718ad34f62eb8397067a16cc6144bf1857e2fc269dc19d0bbd34e61c78cd098fb175463d861718f934de2d18af09a6b32e46558a9d150934ce1818ae69a6314b42f3822f0a561792546cc6d0c6a31ba544ca89151a314a697cab916aa11746564c8b8ab2156c55c4c218bc602f4147819b1842190c6454d2d8bce0ad40868bee9a5706546594d29845a08ac5594d2780ae331a692c5db03360a3c64a4d238baa05bc0598c449a4308542ef4d1f9a3e08442ef4d1f8a02176a68ec5d11936182464b4d1b80aa32da68cc91f1261345e48f892c9a2b240448a4b9391ae23b2607c8d711e530466088c0e981320ec4274c1390762152675cb0d10492cd640788249667203c4154b1b9636200256dcadb0fb92cbe3e287dc99d32b6c3eb4c078f8a1f5a617cc0d185e240a606cc0d180e23ba606cc0d19d22cbc599889e981b303446c4ce999d22cd4675886499d3339c674885099cf3394673883c99cb2c346728826961b2c346098810961b2c6c586880296372c8c58d87ec96472b6c59187d895af2af450b8b3f15ad2b6e5958adb0f8d302e5098a11157600fc5b58028980b2af40398051021e013a594cb290ea23014605876896572ca45958c090ea52b3e5678b9299db33b45c94d13932e269a688c9991349343e4cb89a49a1b25f44c54d0b92fa2622684c953161d341e49b89489a0b24e44a34d03926e251a680c91b125133fe47c890c99fb23ec4864cfb91f6243a67ccb1d11c52bee42c8afa99ef216c57d4cf59066211a679c831108d2c864198848963f202440d4c15982a1fe258acc150fed2ca65948b150e592ca63948740967727a459d4b3193d227b2678ccf10fc12bb667887de982b33c460a87e2965b2cb43e44cf199e22bb45988b29163e2c843c84cf1965a1f32677cb2d0f952cee4f58b3a95a3277c5684b93939e2e4a61fc9cd187d2b3e4d88ace99db26bc5674ae1935a2b82588c9ab15c12c3e4af8b0e95fb257457e4acd92b62b345888964959b2b344b74c2f91d6301e60688d4963b229458e4b2591462c92593c8a1164d303e44e8b2e981b2ccc6068c0f1136301c4554c0f981e22e2606cc0d118d2bee4358afa967321a459c4b3790ce2cda608c86316692cce6758b331822218461788709823304443f4ceb909a33a641c8ce7904633964068c138ffe2c363f48b1b8faa2c8e56d87c296571d9c6024adb98162b6c5958b230f121d9458d4adb95b61ed2605c74f18131ca439e4b138d7a2c4a56ac6bb16252cee59d8ad5181227d256acad513f92cee59d8c0b181227ca605cad513f52b3e56789c1181626e2567cacf13912b8657089bf181626da570cacf138d2c3e5878b1112d12c3e566897295fb2bf4588896695fb2b344b84b1d963a2bf460388b295fb303c4604b1d981a233a592cb25163a301c4584b1d981e22fa592cc0d11992c9e5938b25180e22ba592cc0f11792c9e60688ca965f2cbc5938c0711592c9e60788ba965f30344644afb95f62cbc6178878965f30444434b3996722cbc6178876965f30444424b37966e2cbc6178874965f) (ReplayFast.packedGroup 6 0x307a5ebcbd7052a178c2c585d499e3217c658885c9baf375c6788e870fb533c667887f29d0f1f943f386250fa538664cd8e1913393a161b7837515713a0e02b816f023e189c08e4e81867a314a6a5c4891a9535162f38b3f1a8939fe2e8820f006a3092640c7c1165e17543f787f119021f4c6034bb98bb22ee45bb4b8b9716176273ecaf507ad39ee2ec816317c62ef273cc3e9171f13a45c74e778baa0f8c1c18c6697a30c5c5e885d29ceb17941cb859d19792c7602b811e95e311145784b218bb22ef43088c5499eb33d45908835106e20b4410862f103d2c9e0888de2955f38e42f34bdd97ba2abc6354e0191fa23fc61a84cf0bb52c3e5878e009a172c3c6854b37966e2c9a576caed0fe5375e67887f49c0338046eb4d3b9c02261a592cb251a762c744724e73964a2382738cb2511bd2bf64a88afc9cdb39b42ce85e49cdf16dc16785d69cdb0a642d285dc996305cc2e84d2f9a5e177272dcbed1cb536c650c8db0952f2a5c2f24b0b96161792693c5df0576349a632c28718c937361d58dcc9b6b08846da4daf8326176c0cb81951b5e32c26a1c3b71a85306e60d85da95af284456b4b6594ce2d92716c22b1c59386613b8e1896eb2dd42ec4e6b87fe0cb41978c509b3b08346ce4b2f973a2cba68dcd1b0ba139a660c817d185330a42eb4e67892a124c55a4e6585160a242f84e638bce0b6462c4e6197c232ca72fc94f15f93976698852518b1396e55a8af507220ff472c4db19a5236c272cc37f18ed395e1f383dc9cab117c6bb8ab899b716cc66d85e49ca7041c0b181209ca32d9455a4e4f844a089c5594e359c6a178a66dc5b70b62336c10f85e696cb298c52f83fd16c9393603b8079156530f661e85d09afb35f46854e4b97b21792724ce3f17f217c2591cb2316362f1464087d29c8f0a1c6ee8c269c87390c2ef4c418ba631043038bb2983f17440298c1e959b24fc701ce03129a2b32722c56d133928ee51b8a3b024128d651a8a3902412a2e1f38a8a9c8724ec105893c9c832e545da85e497f323f45fc88fe9c7f23fc47e81e903e638f62ee8c2b0bb538ee47e863d11fd2fe65fc81eb0bb92f3e2448bce995717742888315195538e616d85d90b8a1782667c5d30a22313a666cccd0cc2333a56cc5e504ca030c56c4b0b8b362c2a71bc0d101a62aca71ac3870b162f72719c5d7103e30cc414883e9657174439d8b2a97b704dc5ed4e3187c60e2c1ef4b8d971a175a717c4d309ae2ad2716c1f9032606cc6d84c6d8ba201bc04a8d1c9927038c50881bb0056324a5c1c02b1929312605180a518922d1a616c845185a207c4144b7598aa183c5ba4d85991632ea5cfcb9f0ba5324e5598be31925367e6cf8d85157137e641a8df9106d31ee2ea816718f533be6778b82984f176c613863318d928ce68e806b00da2aca70cc26704ea179455b85671c31293e5278a33156d38ae70089849c5318cc6504e2784e215742f24e2595022e42711cb7109b9388628384dc997f17946608663197d387e02c85d09c3717541438e1a9c3b371c5618ab69c3700d46224e1995862ae2517c5db0bc6066c5174e1788ca3312709c4651c253856059816f023d384e2338cd29c2311942338c829c1f120c6624c3d80e230f42e94e0d91ce177448289071856234c5c94e0b993228d464b4da3887a368a704c7e50fce03e407d8ab69c0f176c0cd8283192938166228a4318f5291608f8a450241343605180a50be1295652a8ab698cb175414185e3070e16546324d2d8baa0e1c2c58c64974f179c1588ba699cf179c67382331a5a2f82673c5e7056a336466a810b167d34b659f8d2c99df11ac0d485dc96572ca45958dc10e95294e2f1845314a5342615a8cc69afb35f46844acd9afa2b325cecb9d19dd304669d8c10964f34ec5934ad5973a2b546738854964b34ec5924cf99a7633e2576cb9d15d92cb65ce8b2c95b72b545ce8ada99e32e746784c0d973a34ec56a8c0c99d72e7456a8cea99cb2e7456a8ce4985f2b545ce8d3b185e2452674cad5173a33a2676cad5173a339c4274b1b973a2b5458d4b23973a2b545914b2b973a2b545954b29973a2b545944b0d973a2b54586882a963f2c5458f4c37986e33b2567cc37159d2b8661b8ae0962330dc5884dd79bae3432685cdd71a152bf66be8afc961f35f44aa8b0e9c07375c4bc4e019bae25ea6ffc0d901b62aca6fec0e101c62aca6fdcbc3108537e6217842d157137de24785dc9beb294455b4df380563262546c5db00562a326f8c59d0bc937be2ef8057057632926f6c5d902c633726f5c5d901a22bda6f4c5d901ba379e0bd8c549bcb266c6e3899c9bc717640be806f18ad378656a8b9d1646310c5e24ddf9a3e323a6eec1df03c217c26c3c2bb1b0d305661a88f111a2236a614cccb0cce30a26eac55d04e617926edc3551a392c565ce8b151bb61f4c6ec8dd51829376e5768c149bb332043df4dd792ea34c44bb4b9d8f0a2dcc3c34c37986e17742d089bc95ab2b542e84d3b8bbe34ec5ce85da9afb35f42e84dd5965a33c26e9c34f066e314261dc5db0606306c5518c3a9ba303546e7c29704f937361a883111a65372e62187c09b932a7455384e49b8f15d42b98ab897ab17640378bd49b8b2ad457a8dc386a20c445734dc18ec6029c3b04dad9b5a32ea6dfc5e30bb611546588aa918b5))) (q (q (ReplayFast.packedGroup 6 0x3c7678e85d497072e0c2ed4bc182222f02617cc2f0bb93aee75d85e69d373a6c2ee4b27964e17626d8ca151b6139661fe8e58981701b46054ba1974217927a2cf451c653bee0698efa981330246084f679c9e3d826b8c30d18952b263b18761159235c278ac5e50b663c527b2c2b318b132ce0d08cb299db33b46084f1f9e3e266a7b1c56113393be677c85e49d8720fc6094f459e8a3b0a678c92b125d2b5656a8cf09ec30ac459f8cd49ebf393c62c4f5d8a0e357a7adc5d902c2041c62a4f15952e3c527accaf516be0cec7344f579c9e33527aacbc516653d4e2ec817d02223532604cceb178630227a8c5e10a16354c7a84f4d8bba123c7a64f519ea2178273ac5e50b6611942938e749ea319c46474f4f86722e7a7a6c5dd08d230ba7a5c5d70b660cf42228397185132066408f009e0b241c7824c458baa059c0688c449e8b3d1441f4db38bba14446d94a63888a298a799c7630ec23ccc6b84f49892a124c72d4f478bc6323430b8c889df701e477d4f45986620825d2cba518213d0e2c48eb095932b247424f419c6e2ef274fce9f0bad34ee69d8992974b2cd46044f1791a6176c2ee88e9186a3c5a750c8fd11fe3a845d24e0d8bb22f8c57b4e3b9e0a38ec7064f3f91e23cda79ece33178620fa531c39114c52ce642b8b389e77176471c8107164135ae4cd8d6b13393b167628c069e731fbc7804f37920a3c1279ac03518f53cce5638e849e632c0c6454f2f821604345594dd387fe374a78fcf1f13393cb61c7855b070a108464e4f2b8232046c5f74f29978a205259acbc51669380647e88ff1c0213342f94f2791ba23c2792c92f1de7241478289209dc73b8c5648d9e9c67205440f8e3310523bca791c85319e13c865e2881510512bc65e88af10ba52f6e5ed81249e3f09d413b8ab69b8f266c6e3899c9e3b0f8c1c18c68981700ac6054d4b8612352a78dcc3511a13bde77b85e29e330aac66c4f1797263b9a78ac5e50b66395473a4f1387fa0ffc55a4ee5906a3b9441b4f118cc20f6a786c5e508be3c3263bc39118ed3c2e5d68f0a9cef17541d6858b1ced3c3e5838ab9061a2a42786c56719853c2e6818d7c9cb30ed41c88e589df311a477c4f09861a2ae2783c3ed07de2ae2771c8351dc620da568c5d902ba05dc62a4cbd8bca32f455a4bf3862a2fca68acef90bc92c8e2b38ab8974b130c55c4c3f987e2e92595c5e705520b0c66c4ec59d8a2caa770cee11d8a2c8a6f0cee11d8a3782773cee71a292b567628ee115a934067738d00975b3b9c5d64adb9d8a2b6a675cec51dc233aa672cec51dc23392674cec519d133b67628ee119d92c6e7628ee116352ca67628b28978b3b845e24b0d9dc23b145864b1f9dc22c7a58acee1162a202440e4ee99dd22b425d2cee917493c1677389169e073b844034f019dc2201277fcee7123132f65e48395197933562f38cd50c56316277ec5e5071a156c5d04d598842356277dc02d1815329e05a8ca69df316cc73a4ef7817a0acc6544c2f8a2636ca606cee11dce3b146068d151dd630ba77acbc3103d371e6b58ac51b8d3bce420880b1669304e6098cf0988b175401a8c449de318ec6484c458baa02d41478c449b1302dc6c44eef860a2ae2776c5db051e3242775c8e71c7623a2774cee90bca27642da89da9dd3276473789da9dcf24442f084d9122530b64178c2c9dcb109c09f85d69dc7052c0a38ab69dc31fec76f87fc9bf7175c410882d1bf53b7e08485d9080604042eb4eb98bce3ae466b4a3194622ada76ece2b13253b6e246849115692e0e1078b829db316345d74ed78bb205f47268c569d9b083c7664ed5875a3aca769cc0918213b462f1819b05623232767c19b18e13b3601881d69d9720d409e8836978305f406a816700de0b640ad4aab8bca117c65f8aab17813b263b1876106f20ddc2f94ebf891e3afa662cab51c5e3312763cb2b1d8b1c9461e87269d8720544148e9e9d830c5428984b49d7f144425a4ebd9ce223d275dc2b104462e9c3158cd49c1f134c7074e83817a3a0a75cc64517dd3ade59e81431bb93ad62ec81091cc537362448dcc9d6719c42c14eb18b3a146c2c14ba1974219b465d4d3d8bae111469e4af98bb205842ec810715f139f62e880a11cf93abe47e8bf511fd3ab6678883f10a53aae2f1821f18392cde05a8ca8946f331c51b8c9e99e333c459b4c1199e2304259cccf1167133de6788cf695f733c457d4c0d99e23032617ccf1185d2f5e2f182b1043e32326dbcdb717ae176a754c5dd0a2234d2753c5d9020e058c5904ea5855a2b4a6f4c5d905b237a273ec5d1005e3472531ca6714c60c5473e4e598a463962643c5e3017609946434d8b908630b46198d8a9b130aec08f4d6b9c4e375455b4e57861e395a6f4c5d91bd2183c6b54a958bae2a5432d8d889d471f941fc87e69d4323f426388fe9d3f2f0c41f4e1d9baa38726a7cd4f088a174a74ec2af15a53a6e248831319713a662f28cbd0cea330a633c445072e107270cc99b133a15a470c4adf91fa23fc56f8da6999333243298c669d2f0c3c1f383da99072b2455c4e1d9c4e3872520ca4119053a5603785d2948f291c6464e9386222bc2748cc8b08be3302747c05d18813a361de83ad0bb22c840b085d49d17306462b4bdf91fa2f7c47f4e89870210841f18c9c983f17440b185d1013e) (ReplayFast.packedGroup 6 0x310c2ea4ef18b8217827d4cfa91b6e3bc42ed4fd79b6e0a1c7594fd589aa13646a34a7d94fa32b27e9c33d0a162a7a7e7cab91ab20cd420e4ef19de23f3a7c9c4d71f253f462f382c9175532ce0c88cb29bf337e42f24fcf9b6e3ea464a4faf8bbe015c15a8fae9f9b16642c28eb298c7318c32f8c6a98ef0e1c1e64f9f9f3e24f26fcc59d1df930c67658c311bf132362f28f77071a3a646464d258bb6083c01a8d24950739bc2d88cd898933124135826f1a1936b66d685e498972a1c6258a831571355e6ab8c769a47348c2ea4bf78ba60c545fb4fcb9cde16bc75c4d8f87ce0c241ee4b4b861a0f9c5a54eef8baa3bbc6c74f778ad23dda7e4cedf022234f26bbcc19030635da7e3c07d00f6331a7e2c5e71cde16cc66c81110bad3f0e6eb8ec717393f062f285b308d2330a7cdc33d0b663e6a7dfc2830b3a2eba7dec5e7058e179c16b811119b13eee2e085d89f73174c18a8513088a0cf46264ad382d62b4a5d7c28f1b6e2ebc2ea4c818b423a5a6c7c5d5075a2a2c6c74cd1988e2b0c6ae4b77983210fc5bb4ca7822a329a6a8cd5116a935d673785b117552a5655c8d590852041c7b64b8d8bae2e3419a85b3072e2a546ba8ab91916117c2a94fa380ae3e8a5f2c5e715ca2e9a5becb7d17c92db62f382b1043e2db266bc5d102c632da63acb71067a31d256cc5e50592087c56c4b0d8b3a2c1a68bc5d91c6e2bda573c2ff06162b9a69bcc19030634da701ce031a2e2502644cedf16e929d619e8a749ee7179c7b98bee9c533e7c7144fb18bc6087c5f2c5e3156e2f947d84ee1875a2f126c3c16f1b0d37866f08ee10ba9321e2f18c870c6a32227b2cf650bcd39be73785b50bc934ce5388a6f1b823dd42e94aed95da1f946eb8b2d0f821efc31187e69b4f369c2ee4bcf979e34ca58dcb1b1619306e33b8c1a9be3088c698821f1be23b6276ac5a11da9385e28e8e16946303545184eb588020fec75a4c899912178a611c1b518453c6678c85e69757179c5d58cd6999b33342eb4cdf83f6337a6cdc1751b352cee2eb8b3b19a135766ae893a9f233e446404ad18bb204445684fb7944228747044fb5944e288c7044bfd875a2ff2691c0351a4528fe5758c98949b29345158a3e97e33b7c5f885a718b13ebe7d785de9f672b1c6234fb183323d1a6aec93d1c863572748ca7114da17942ce8e9097772eec2f24d278bbe066c6934faf8326331a7d6ce8518993eae04f8d1a984f0a1c6134fa98b1616242ea80350bb53e9e62780a706d13cd62ea82871e6939867308ab299bf014466f4ecf8bb60a0c7674cd381aa0ee42ec4a419482334a58ec163056a041c58e4fa5927a24ec21b84391f3d3e8e08382b514893e8671c85bf18b12eee294859d17753e7e27584f10be52f1628d8bc49c2f114c70b4ec18b463b0274cc5e50b463a627cec5d10062028464b4b0d961a3c8a711ce2317653e6e2858b6098272d1c68e4b37966e178a5b6cb6d0bcd366e1098d9a94630ef45e2c59d1d65328e2ec8be31a9a045c67c4e298bbe38a46514d8b902637ec4178d8a99f317640b38cf89ed317942d18f689e8b1774283848f08d232e2699cab51aa634ca586cec7173a1f6c79c8815161a3d145e24ced904233b2702c5d30e9a37046744e498a163922704ce091886175263ecc7d1c0a28c26cdc28d1b353bd62f382d91a8d2b562ec816301fa378a73fc5d100ae05bc73f4b338e7617442e9874d1b8234025e2cec7173a1f6c79c8c07178a2ccc4058ce515aa3bd46094f99850e37425a7c5d30a16174c5a782c90bae0cf46294da7813e2d1c6d381a318e52db61648b6c991302ec1328c8894f7133453d4da783da369a523ca4719512e065d68d02984709fc0f08c229dcf07740f18ee698a7314c5c04eb78666137a773cee71d6d3e5e0e381c9184931a61f38c689c272b8c7094f259c063c9449f4f9596e22b5a6d0c5e5131e2e546d04caf995e176a773c149028a2ada53dc4cf0be53916722899a94ff29fc53d8c689837306c5f64e339c663b9a7c9c33909b93cc62aa85571e613e465978c431e713a3e2e9809f1d1d3d8e7b1899a9f1f0c1426584a49f1b32c468e4f8b92123bfa7c4ced3186634027c2cd0119d63e127c3cc2b11a53e166198ed29e6b3cd42ea4f83983236a27c0c06f1b513dfe56f8ac517bd392619e84e298732b7c61c8e48999f17744748c351e7d2f5e1338bd69b03360473d4d739ae6333a5d4c33117513df6271866909c13dee61e806f1a9d2de62ee851316f12bf649f8afc9ef339cc47a4b45951e2e7a66fc11319bd35262eb838b084235226b3c5dd16aa359c1878b449677196c5d44dad872e36b2774cee916753da62f283971ed13dde1c68cc29a932ea432d8d489eeb1d8c74287609ee7191c62c4f719652301a7b7c9091e05345e4958d169bcf17640678de69edb0ad402b81209e330b0478c4f6b9a3a177a7b4c5e50b6611a474c4f3d99de3a62599c80b10262ccc79e4c11926a250a719c8e9172534064058ce51da63bd46764eb79d6e05046ee4cf99c6e2d7a70ec99b1c3a2672592ce2d16862aca783c7e51e0e1f9a649c30d07b5284e50a8a1319252bee57d8b2499ef33dc67c4b3195f633e2774cee916613bfe77f8d009b8b3bfc4924f039dfe248a576caed1e05375e6eb8f029e031fc47804f619ec2179a733ce671b89)) (q (ReplayFast.packedGroup 6 0x290a69cc5d70b6634e27fac8211fea175a660c5e508d2166c6608a9316153cde79b8dc49b6b06f46da4f578bce0ac47ab4ff79fee311a51bc19b056228da5d2c5df041e01445d24e079ef23052775c8db1dd530762ed85e3183a03ac7034ff59e523fd27aacf291ea93fde1f98f9e9dd7388c7754f038702332259bc227166d327e2ef819b0562327a5d2c5df03360ac46634bb38ba6017404f8bb2984f309c2ed4bc38bae20845e18ba4982b3dbc60a8f029feb20a4603cbc31d593a1e1828d629e030b1416085f09647066c0eb4d0980ae342271ec4d90bc13d162cd8f449d5f3e244058d8a9537236c54d4aa797a22a9a63fc1171bf9303e46e8c0e9a5f34bc2ee4c858bca32143238c7e96df17645b7862118ad334e5748cd30ba93a864cd857113392f7e5ef8ea10bb630d42ee4adf95be3abc71e4f779d8e29dc3e04d5d8fa63572775cf6f1e063bac4784cc38bca330c7bb8b229d8f3b1c79c8f011d0e301a697c50714f9350673782c91981386e16182c71bb9290e79c8dd916513cd679a8a431c352a9e02083d6954b2a945538c5e97272d8c6fd4a338bce0b647984db9860636e259acc07166932b626b8e209acf17742838d66993b3fbc64e4ced903e2cd267dc5a308d212d252aced1148e2952594cb291e723c047438f709abb32dc3ed8f0114ee1f047b84b1f963e35727c8cb2f16c633d46fd8f9095b732dc56d4f0392163c0a6e2c90b1b893bfe4858efe9ce739cc67d4e239ce623da738ce7119f52a6e73888f69e4721047914aed95da205a6b4caed10312c565768b149baf375c40b4b639bae2062597cdd7162937866f088149d8f3b1c5974b9d9d8e2e72594cb29165d3cfe79f8ab49aaf3c4c6ab4f419e82176262ec10718b92a562698a949a47348c2ec4fdd9fba176267eccfd0bcd3eae7d585d0994f089c6534fc58b5e3f127bbcf770bc92ebe1418bae9f033e042ec4bc7978e176a752c20d1d493e4e2858f929847308c2ed4fc396e2388270bc48309a6385a6f3c5bf0bc13ede3ed8fb71e71357667a8d5c9fcb059c7f24b7f8812101c5bf4ff39fe6212c6f3881915f62ce456a8f889f232ce457d4d5d9aba2bea5fdc5a117f532de5948b9c9f773eec65b85e09f773eec2f04cb78b8232da7c4c5d7103e30cc5a74c31813e01540464fb79dca3edc7518c3098cf0cf42d98c66996f32dc5968dd710962cc46f38f891f221784594874b0b862b5265bccb70b8217826f3cb15103233d265bccb7173a375c58a87bf02ce1f044258b311f1233d440c8a7701fa379c2e185e0996f32dc594874b1f8617042f04fc39f86212c598806f1f1205f45b14cb796521d2c03787bf019e1f4c5768cb70b82178265bc84b16623e240be8d230b8617827c4c81f0bae2c546798cf51866202c40b4b898bb205845c44ce599ca3e22664ccc90ba934862e88d21196d32a651e8ca894fb29f46b44e978b463a5c5838ab89c2b015c15a8e1495ff2bfc54d8e229c2b042c70a4f899f1233b25c1c5db03362e0a5e9c5dd170a2f4c6564e8f8ba601bc0be8e8e9a8f179c59f8d4698fb37f45ba4d378bb20c4c69b85d100de31f2558cab11745288e2e88a2514462d1c5194feb9fd6179a65cc33d0a1613725f5c30517d529f653e8cb89acf177423f8d66985330a42eb4e3b8fca1f9c7db83ef1b8d333e6678e3b1e6d317676f80fd18ba175a6c2cd850bc9355e55a837d1aad3c1679b8f051dd62e4a7d7cfaf0bbd349e2ef820f1a4d3cbe2ef8faf1e5d2a5e2e98a971a822ae26b9c5d3069e0cdc6b94af38ba6142c5794b598bba2d545ac85a3061e34ba7f9cdd71d8e2e726f9c5d100ae083c0b18df29e9f3d3c2e94e579d2e198472b4cb1996210d462b4ff19cde16bc5d54fef885204ec2eb4fed8b8217827f5c2291fa13fa647485dd19f633fc78d8e709f5f083c7d74fe7978a17927f1c315088a3f8a6e1c3bb092a370a7f2c0d5177136ce57282d919c137de6fb8db2953b17742478a9c94ef1f4c6218fde9abb362c59c4bc78b12114c5e34f4182c23d02662c46519893ece7d98d5c9d37177423485a31d353e7e7cf893a9c4311a47104ea582d20b4c1498ea499fb0acc10f8cd899f733ec67e8eeb11e936c66d88a770bca146c68a4ec188d23b02603cec7180d3f8e19e851306d13f862f184550ab2318a74fce9f1e4532ae08385d8953b17746d985a1153a32aa7efc7db1e71318e63185e2997f34c41148cbe9f6310f45cd4a218bb606ec5c14a27944a289c51085e305623ec27eec1111bcd3f6e0bb817f0be1348e07e8c7d82c6315a705cc971c1631f254ac50708c2137253aca610ba61114733850b14e93cfe22c8451198930a6222833d18512d3e4168842957f15ac2b785f294df17942e88a6f157e38e42f34abf8bb201d403985e7022a2afc2f08c3d1a5201bc7988bab1faa175c7378b4f1e7e28f458e4f3f8ba6111473782c91e7d3ea62c48fa89d130e2c7444a6f8bb2174403a80730bca179c6948b3f0bb2179c71c8d46969f30f42eb85d900de183c5ba85d3169e306419e8fd314d629bc1c58a9519953cfe285833d15e630a4188838b1c5e2d3a615c5dd11ce30ac79f4f318bce04447e84af38ba611145794b4f8ba611145a74cbb8bca146c2ce8cba95632ac41b58f309faf17547eb8d229ae3174c6458f311ae13f567ea85de9fb3) (q (ReplayFast.packedGroup 6 0x3c9c7c34e2b9c5633d453e5029866a40a250fca1f1d963c7c8134f8b9d7a26047b78f8b1afa37147568835106e400c772842f19a238646b690259a1e397c8124dc593023bac7828d9913362674779856904ee33c44978cd11b89295e52b8e649f2734c47c98bc8a053137c2798c9ea04f3ab4782500f9afa403a812cedd14fb30dc6838c3f1f97170c7744b6d843e3f4271ece3d16da38bc7e58bba998311a47988ff1198229f2808c1f920212a4e6078a92a02b08dc11c8c58a01f35b472f900e997b129c1898cbc9b8b397c5668d10999f239c6674d118bc6260467a8d11186e3ba461f8d0716222e544c68d929e73300c32a8b06a01f178c4bf8bd9201d3bc67788a6e9e4b2b346078a93125d344e72f8edd1a2630dc7748c3f1a0e2c446e38f251b2533de60c84411a993c1675e8d991e6e247470ecef31dfe33c470e4f879e6e3e1c7824c51961e31426cbc91d1de52b864cf8ae09dff24ac77f4adb973a2b6c5b18de116723bac6b68cf1127624f47218ef309e6365c6808c0e9c3b35f470e500f9a1e403a70ecd0f1c39405e7b7901698a3344c628500d9c463dbc6b68e5f161e3c9c779892f159a34ec6898c37201a3ba2597cb9d15b62d8c5978de119ee2ce47388b81175a24ec49e8e431dd613cc79c500d987e341c8068b10a02f343c6b68e1d986e397c7748edd1a0e30fa679c92f19e6397c76e8c2b186e3ba461f8d071622387480b8d929bb32e746ec8f769487357465b8a429623268c5884ae193462b82567c9a1159d341e4d08b109c4723747114c37935230da7c5cf8b1a0d3bfe77f8d06975b2eb46834d039f16340a616ceff1a0537866f08c2c9e533ca46164f059e0a371251fca3f0ba12d4660c80f516a13d267a490149b2336442f2500b87f6402a701ce030bcd29d63248a749ecf3d9c2f34f5f9ebe179a804d0090bcd407616c901c9d1b0edc7464b939726175a740ce810ba5408e59c8b1f1e053d0615a8f4103f63dca80fc2b51ee607ec0fc901ea043178c0cd82b1051e2cdc77d8b3ea03f058471b8f3aa03b08a47cc501b967a2c8a80cce071dd623a45fd88d295b72b6c7bb4f99836a3e626d0c5e5131e2e546878edd1256368269cc5d7087634e280bce431599405672c8bed1e7d3746142821d1ba14036725900c9d63157c7444c559bc220a2581c5a1062a144c5814de9923a34626d6cdad0bc933362eb833508463332805c5b3072e10fc7e74d918b4611a477e838d1a623fc474c4e039a523f4268ccd191c0533c66788cf29fdf3fbc6c84e4d8bb239345c54d9d82ca36725a8cbd107c1404e0f190129ec7266c4ce8f630ad215942a18b5116f52cd63e98b34a02700cc5914c218bc60aec6104b358baa1efc6218b34999f333c4904e578b420eb472b4dff83f22fae0fd8dfc985738ac6898bd9131d392e5ca8e4a970f0e5c2d18315088a2e1a7bbcb9d1eed391e2ed80351c8d297e52f85e70b7e1782766c1e31d99333e6678c2a9fef17547d28f9f1fee0fdc5f54a75846208cc53a85d8a01f3b74628c9a918a129d65f18aee969f354c7354e818a163a02792cfff1e493b862c58ee09f6f0eb47a14ec789fe2d6a6eccdd91d8d2c464d48b10972720845c98fb7169d3e6e2698f9a9ebf0ac47af4a5f94be29d42ec900f1c7237fc0b38fdd1e9537fe53a85d91bfe17542ef90130bc216fc71c807300ea05ec8058f670bc6162c0888de90ce2403c3078c5501be3ac2809ca5f1e96403a6ffca750bb238e40838a750bb2058c66e5011856208947d0500f9c72403a5b6c4d509b22db2807d00f14ea17642ef901103f607e46ff85e10b7e404c53a81630bb1404e5378bbca023403c2ef85e10bca16fc15a8f72a01f29d408385d8a01b25fc6c94da1934224bc5678acd1dd2260c6d0500b8bb2036408a8b74a0130ac459f8f729aa32cfc7304a5f94be170c2f04a5f94ea174c2ec806f03062d9a6d0cda114bd29d62e085e09bb337647ef4adb9652376456d4a5f95c230fa628cc3713423ba45888c3e9a23344c7158b95131933d64c18cf49e07239c2ee8cff1f0e39c27fbc5d5188e3fdc7814e2b9c56344267ace2b132933ce49a89449a0f24cc6834b15962a33ca597cb2f19e92abe58a8cf4986f272c61b4acf93962b3a61fc9cb187d2e665cc8aae9c3f387c6284d37875634da662ccc515693fe62468ff8946f28dc2ef4ba99752175a684cd090bbd297652e8a5f14e93a8616a8ea0994f03446534e079c0e40126f0cec71bc13ce66cb8b1a97b703fc1598bda95b72b6c79c4d05975a3412591c28f16453fde62383f11fed30ae2ed88d118553d167a285dc9a73175c2d98d391aa13fe62838b0388c212d27c9cff11f252cde59b85e29443176c0cd8a209d430a0415c821315a539167228ea116063fe2615c8db1855320e4cd899d1b2a09cc5644ea38e763e126cbcd971d46320a6d6c59d1b59401e7228ea10be5401647385dd1ef23ff27dac8291bc23ed47944ccf91ba23c46675003906e3fbc41a500194d229ac5ef4fff943a287c56f4ffd9ede3e1c7754c8399063822797c5df02162cfc7974ffb9b563d3a7fcc99b133a39146f285711b552ea62118ba89ebb3d742ee4fb59f6a2b22692c5db006a083c0cd8d250c763bb2656c5b3067632b2735ce2f1cd52c2e698851f175539ae7358ab495273c144904a438fb6) (ReplayFast.packedGroup 6 0x39c46828d7d02c6174c0378dc10a36263c39d8c171cfa371c6878c371dd230fc6838edd1cbe24ac6b64c1791a217842ed891d0fa6290c6ae8eaf16723bac28d898f103e175c621894b0f7e305c7c283e5152633c472f8edd185630dc7748c3f1a0e2674803853109fe306a6a5c5df0bc234542df8a5f0bae146c2f285331256392c46885c110961f4c619881f162a2cc43a68a431aba3abc59c8e710ba601bc6e0898f0afe310c71c894b1a96135c39d8e051e423ab448e8eeb175a36e45498cf1125e34ec5668de9188e400472b8e329a97178468a85db0b7e297c2eb851b0bca14cc49585351c9623442e0884b0fa630cc40f8b1516621d345218d5d1d5e2ce473885d300de37044c785210afe0eb46218e391296396c60d84f709f2058c39d891d1a9638146238f2117023ab47758d6d1a762b344978a931f0a3e043df4db98b82212c7c287bf02ce3e0662e8f949627176c22a850b090e16446e48c5f02c62c4a7b5caeb1ed539a60838ce0a017175c1c58c29020e35d2634c30518d129c62eb833514e229a47a583971c2e16cc80585d31cd233340378f811dbe3c4c6588db897ef111428583351c72353c5fb84fb1efa041c5414dff95c630a275acf4b0ba6175c2d9839714d229c4666833520163b7c75a8e691bfe2dd2792cce51e4931f62228b089bcf0eb42ce8f389c7338e46f385e69d77179c08882231d762eac0fd81f9026231f27acc3bd1eb139064c085e317be390480b4b0d94be360c5868f391d2a2dda743ce870ba92e6e21d8b9a97232e442f34d158bc617842ef8d150b8617042df85bb0b7a179c1588b630222404466a8d4d00e601d45f18e4f1c6e329c66c812b16e9335652f85e30bce04445b685e50b3a0ac42ed85e1090e17546f88ed919aa3f1426c8f9315aa174a6a6c5e71a9a345c56b81fb025a3ae2633c5e702ce2c9c2e9850b02222db42f28e750b660cf42228a5d1e26319c2108e7900e630f403a8c5309b23d5a73ccd4d1a2e04bc56b4f938baa16341d6859d0a163ce46e68f931792117c2a283391dde3ec45e68e7909c52d8e2f185df0bc234542df85e70b82170c48e898116c63d2c2e98b070bc217042eb83970bc6177c2df85e70b8616cc79980d301a22cfc0838f5e9e6717847a585d30b8216fc2f385c31d4d2d8e2f2898f1de2087c5ca8b6302ce041c7cac5bf0bce0ac42e085c31ee640445de81fb1c6d2d8e49588d11096297c3e985d71866207c58a8b310bce252c2f085d50f7e310c5968fdf16c63abc59c8e71020e3f545b38d751f2a297c4a5892b00ae058c2ed85d50b1a175c2f084870a163ccc3a5809518da30a46908aeb07220e2c7a88d6315323182799c8d10fa6175c619881f162a2cc43df8b2d0baa310c7ef8b631d5e2ce47388bd71d5a3bac5d68d7d1a1e30dc7748c3f1a0e3b7472f8d6d19e224ec49e8a9309da2c5c39d8f331da53e562e9874d1b822f5c7568eeb175a35f46878c371dd230fc6838edd1cbe33c47518a929e673ccc6754f5f80de179c6a68f5f1f2a39a2583c5e11a2a170452f85d700de0e5c2ce85bf0bce170c2ed84870bc617541d6858d1db237c42d98fd516ce30647348b07066a0cec72a8eef179230ec18184f5154a2efa68ac5df0bc6178452f8d1515570b742e0857d0b7e16042dd85bd0afe179c75d82b10446044426c81f903f63cc466c8dfd0bca39bc5ba8c1902fa04ac2e98aab176217546538e0c9763174c2858f0f06662ec45b084e9151e13bc5cb8b9f07be0e4c6a94d159a2a176c2f085c10afe16f42dd85811b76179c16e85df1abe29bc57c85e10bb60b7468a85c10b02177c2f18dbb14be175c2be85e70446175461785d3020e3d94753901117d530be2ee847f185e11146e6831517e611845a78ea89abf1774283847f0bae297c2d98b791d3611a46af8b590ba612dc76f83fd1e2601bc6708e2f152a17546bd840f1d2d32e66ff8bbc9a2b178c6dd85e70446177c2eb82dd0bc217042be85810af215fc68a81071ae934562eb85df0bc6176c52f8d150bce177c2f182971b6a32e42f185df1b6a179c7a58ea70ba532e67788cb91ba206fc0de8aee9973297c42585e71d4e23443e985d71866207c58a8b310f7e2cb42ea8c431fbe2d8c7578b391ce2178449585e7123a26042f1894b0ba61d2c52e844518522f5c7188ae307223ab47178eeb19723f4c5d6873b19de3dd46be8f8515fa321268ac5e51a2a3d2c67785d300de34ac56e8dad1f063c52695c5e70446038c070827b167e34ac5f24dad94be17947a585d300de175c6d68add1a723c5257eca93191a33c44978afd1b412b767a585d30bae108c19a8ccd15ba322269cceef1b062dda5c8cea7020e038c0708d449b6b179c07180e1167e36d45f24dbb8b7e17825accccd0bba175c1cb85a308d22d646dd8b910ac634e45c24bd79aba1f4c2ea87bf18863dc47904fb58e962ca47da85d2991b09941338e8919a12e9e2ee822305622e9c5b684d9191a34ba628c55b1d112eee76f8ccc998333045dd8e2e977337f45dc4e4d846208cc13c8e4c955f37645574f239ad22aba6eccdd91ad1290e5218d6899db2b3469d4f3b8b7e3cec2f34f559eaa301c6768f229a77397c69d8c509b2f365c678500f92fe34148074ef98bc60e5c2ce85b31df22f5c6dd4cf591d23c1274dc5dd0a0e3a6a7c3c8e70bba))))) (q (q (q (ReplayFast.packedGroup 6 0x177c58a85dd0b420eb46178d4a962b177c2f08e39162a17047d885db1a2a16442f085c10b7e2c5471c8abb1e9e3b842f28ef10bce0444798822b0a1632dc5368e87061a058c7a98af71a2e33dc0748ad71a3a2dc47d64cb78bc238e42e08cb715aa1d2a65bcc471256176c2f08e391a2a16fc55d83870bce044452f8ee10bca2db448e897f1e6208ac16483ad17f623a44c785c11096121c62188d112961f4c65b8d5d14863c8c5988b130fa6290c6ae8c470bc2176c6e6897f17f623a4770898f0bce212c62188d11296299c5328a531e7e1cec5f78f7519d207ec7948d1716721efc5978b1b1afa323a589cb1317262ce47388b811afa323c7fa8f711e821efa7d8cad50ba53d3e2f085bf0bce170471c8f0f0ba6058c5934f0f870e164452f85e1155638e42df85e702223fac2f28b010afa0eb42e08f0f0bc2142c71c85bf0bce04447f585e514be15f41d685bd0b7617041998f4f07262e847d885550aae2e3c6d58b5d09f62e7c0b18b269e9f0ccc2f0850b1b9a179c0888feb0bca385c6a98e2f156a2d745478f4f02c62c9a787cf0f1dde306406a8b74957734c428d85e51e62177a58ac5e10b7e17044258a5f075a16f42dd85db090e34542c88c431c7223444a587d30bae207c6198e59162a2cc455d85df19c23b845fd8bfd1f9a263c77888e9185a25fc48e8a7914d2400418283e719fe31dc39d8fa51eee37647578b391d7a3dbc6828d7d19e6176c2c8838708a62f1c5ee8ec699e7355c7028f211d5a3664779892b19e529e62ed8abb1a2a30b448e897f14be17842438ce117fa0eb45fd88e90b7e175c72c85df1dc23bc44c78fcd11a2170442587d31866207c58a8b310b7a16ec6218e391296311c53c8c470bb634541c3891d12fe297c1d68bfb11d21784770898f1f9a121c5fe85d711a2170442587d31866207c58a8b310b7e16446218e391296299453084531c1e3d247bb873b1c6a31ac5ee8ab91ab235a47578b391ce240642eb833519de39b42f285bf0bce16f42dd85db090e1644222850b1b5630a457183d5190a31341b481631c4e09cc27c8b471ed63182614c5d7088a0cd46148ba909b6102c65a50199c0a3c847568d99203234146be892b1a2529e66ab874d1aba290c7578b391ce21cec7028f211d5a40646828d7d1256323e6cc90191a25355e2eb85e11b9a1114285833d1aa638bc6ab8f13191e29e470f84ff19ae35bc7d383d51675344e6b68d12985b34542ed8ce10bc216fc2ef8ee11de217942e085e70b2230b4743816319563e52616cd1514be17846708ee10bca16fc2ed85d70bbe24ac72583ad15762fec4748ef1131e23442e0884b0fa630cc40f8b151662179c6218e391296311c61685e11a2a176c2438a5f0bae177c6238ce11dc217942df892b0bce37c47258abb17fa39b41d68bfb11d23bc44c788d10b82212c3e98c33103e2c5459885bd0b76310c71c894b14ca298426984531c1e3d247bb873b19de2ae46b48eaf1a662ce448e8e71170238443a68e051e423ab480c8d991ada34ec566892f15263bcc7c28db911fa23fc71f8bf91efe1efc2d68a7b1482366c5658f00985b2c4c2e9874d1b8235745218eaf167239c475e873b1c0a3c847568d99185a247480c8d6d1a762b344978a931d46059c0838f949d47207c2eb87d30f7e3a8a708c5d71ab22ae42298e0f09a62b047368591070e11147088e130b5a3b7c2028bf1199235d40fd8e37150a30a2664cf4b0bca175c2228ab91ab2384c76f840515ee35d46648e4909d22e5a542c3cf199133862ed8abb1a2a33842f085c1150a174c71c85bf0bbe179c6bb85e504522e426bbc06f0bae0eb42c8838714e22c0455c8d771ddd33862f085c1150a174c2ed84870bbe16fc2f38e391be22e42542c57d0bc234542ed848714be175c72c85df157616fc2f383ad0b7a16ec2e08591070e38e47a58dcd088a17947788e2f04520a5c5898a6508a6383c7a48a85157235647098edf1aea338472484ef09d22e5c0b18cc9177a10146da8e34950b176c1828a8518bd384e2eb833d17522d247094b138bb617842438e591b9a38bc19e850b088a354c6ab8f131cd629e470f8cd716263c247d34e119e9617942298e0f0a8233bc1338e11190a39bc6ff4d779aee36a255dcabb1a2a146c29085e10bae39642df85db090e37342228d5317da3c4c2ef83371de2142c7178e6b14f2387c66b8fa7061a2c4c55c4abb8bbe352e6a5897f11a217842e0884b14be1f4c2eb8c33103e2c54598874d148635747578b391ce2345428d898f0afe16fc6218e3912962aec39d8e051e423ab4666852f125624744ce8eeb175a35f46878c371dd230fc6838edd1cbe35b462390011cae33d2666c8d11536178426b85d7067625fc2e0884b0fa630cc40f8b15166239c428d898f0afe34c41d685bd0b7616fc2ed84870b2238e44a58ccd17be401c2ed8591070e11546df8c5b09ea2a82803cab915160c1472b8c7711d2247421b8d991dd638744ce90070a6213fc7c74abb9a9625fc3a685d31a2a14842bf857b1a62175c619881f0bc217044258a5f075a16f42dd85bf0bb60e1c71c8e5b15760c0c0b18d8f188e3c4460b4ccd8bae0ffc6668c5d1ae93c462f3884b19563ab45908bd701a235126c7c3e71b1e0c247884c179296234448e87d30e9a290c6ae8eaf16723bac40f8b151662) (ReplayFast.packedGroup 6 0x4445d582c3041e0a0c0cd8ea114423b3c6118f6103be03847ed8b749bc706d4088820f05b201bc66f817d1bc634fc5c58cb102d6386c1de8dfd032631c46378aeb18c936462ef85e705b204445d58e6f1466352c2f085dd1b22178c2478ba69b2317942ee85a308d2141c74d811105b2364474c83931c5e34bc26e8edb0672174c0b18de29723177c5c88a6f1de92e462f38d4b0bbe0b645c8811114663aec5d585e3026204cc7b48b750bba038c07081b5167e30146fe81931b612e462ef85e705b23d2c5c885d299d7174c3a68dc119d539462ee85e51cea3a6c6568e509817302c5788a1296430354143803502ce083c16c806f164230c408a8117169a293a5dbc5e1090e179c16c8d4b176e175406a8dcb203a179465c8231046629d47068efb178132e66a58bb71b9617542f3901d0bca06d42ef8ea501aa00d410782d90bc232e40888ad11756386c5918feb0bc52f067e485d29b972edc2ea85df0bce372c5198bc10bca2de42e94dcb9b96178c5db85d50bbe179c16c8cdb0bc1372e5db8d4b0baa177c2f385e1174e372c5378e68976f177c52f8bb714662aac2f185e50a3637e47a74aab955617825d3ca330bca17742d185e702220b64141822303362eac7378469174d2ede2f385df176e352c67181b50bae177c2f382d90bc20a0c0cd8db5075a3b342f283970b3a28dc2c68b0d1d6a146c53885b31eb23a447774eb58bca175c16c82231a960a0c1d6859d161a16341cb85df05623b442d98cb91d6a36b47868cc2976f2edc2f185910bce178428d8fe10bae31442c882d91eb229c47774bb78bca29bc1148ef4946f177c2f382b10336088c141820f05b2038c0708b3f174a28dc5db8c9f1cc229547378f3c99c7179c2ef8ce30bca29bc1148ef499c7175c6a585e10bba2d946568f5d1d3638bc5e48e510932338a661c58d1d0e17941cb8cc31dde150c7444db58bce088c16c8db51b9d36ce77d8db29ac3175418283e71ac231a26f5cf711ea93c7e2e9899d1e3e150c01e80a115fd2df6050809f16f939a616c8e6898d331a42ea4c678bce04446338deb142a08947b04dcb9e96174c03782d91cd132e67a585d300de0b647344c979f4e325a7a0c5e7020e3dcc0fc8f409deb179c16c81631dea041c65c4a338bce08a45194c558e9a35743e98e0518aa372c7904fb59f6a35fc7904d4b8bbe17842e08d4b0baa38e45bb85bf0bce04442de85bb1a2a176c7f58e170bca29bc7e8822b1e81385e0b385e7164e174c2f0850b02221624243859d0a36385c7a18a3115ea0ed46a18b75157a135c19c834f00ea30647a88b9f189e380c27f83d115622e827f5c1671c7217042df85e7164e174c28581110b7a16ec2c48a5f0afa16042bf8aab01aa3f947f58b75187a01d45378c1914ea3f847f88a9706662a1c5cf8311151e0db45ae8ab11c5e0e4c65d4feb8bce04447f54b7796ee177a7acc58902ce146c5188f5899b7179c0b380d51cd23d645374b779a96176c68a85e10b7e179c2c485d51c722ddc1de80d501a2034c5e28b3f1ee61792804c5e7167e175c158900919b62eea7b9c5e7056a041c7b94b778bc217042df85e71a2a352c2ea81671c72176c7ac8a6f17113d662eb8a5f0b3a146c1cb8f4b1c2e16cc2e9806f16423d645bb8edf17193a562228e949a97177c6a585e10b7e179c52f8b150bb60eb46c18e390b822c9c2e98de70bca0b244c7874b0222234442587d3155e2cc46ec8b9d1a2a36548018a6b0b7a16ec4a58a6f1fd63cc45b68b0b17f63f34115897f0bba23a448e8b930bb6179c6f385e505922c2c5b6891d075a3fac5fd88e90bba25fc537898f11a2212c3e9873b155e2cc46ec8d9518863a2473c856f0f7e36947648de1163610dc59c8a9b1b3230547008e711c392e4e4108b93167239c44958fff1d5a3d045eb4fff9d7a3ffa6a5c5df0bc2345458a85d71a96297c744856b0ade0f8c796838b0bb60eb46c185bf0bce16f42dd85c1090e164471c8a6f157e297c58a83e31a2a175c79685e10b7e17045378d4b11a2212c3e985db0e762abc5988dd91eee3abc59c8e71131e207c1d68d831b2a400c53585e70b7a16ec2438591188638e44a58bcd17f62ff44748ebd17a638e468a85e10b7e0eb42e08b150bb60f8c2eb8f2d0bca352c2c885e71b0629bc5e68bfb090e2ff47368e890ad615bc1c58ac70b7a37c429b900b0ba63e5408385e69f2b315c7ca8b511b4a3c745ad8aeb09fe347465780931b4d2f4e4bf891d12562f4c1f185d71e5a29bc2f28e890ad639642f385e1090e16441c3900b088a355c11581071a92294c6de8f73080a07ec68b8e7697a738147908ead1ffd2afe2ee85a116123b545cd8c1916ee2afc5e98b8516de2d4c071827b18fe13fc6778daf022e35427ffcd99182a3c1477f8fff1afa3ecc6474bcd94be0f8c79685e507162b1c1d68e390afa08a47188bcd18322ddc2e98e6916de2d4c071827b18fe3c7459f8cb315d6304a6a5ca5f07160f8c2df85e7075a170471c857b1c622f3460c85d300de2d9a58ac5e10b7e176c68a8e39162a352c55d85df0bba17842c88ed50b7e179c08885a10b82121c71c8feb0bca3c3c2838e9b08d2174c7268ff11981352e52f8b150bba16842ed85e10b7e179c2e083ad1a2a164471c85d70bbe352c76a8f69185e08a45c885d29a9717842ed8a5f0bae)) (q (ReplayFast.packedGroup 6 0x324a5b2c3ad088a16741cb85b316ca3e6c6f34b4b875a11142f28e750b3a0e5c2d98b651bcf379c5a58e931e2638bc7e98fce9a4b17846a585df0bc634d42f3819b051e34942438df11ded298e52f85e1176e177c2f18e510a160cf41d68d35088a260442585e70b42298c18a8b871cae2c242f2898f188e2e5410f901b1c723cc46b98a5f0fa6179c5db85df1ca234d46a585e320361efc5968a771ad22e1c2f2821f172a395c22283ad1612311c4c78f7b1256310c619884b1fe63cc440f8f891672307c7568ec51e41307e2f0891d0bce178c158819b1302083c4a58e73170235f46878c371f9630fc6838edd1cbe35b477588d302c6015c6f78c1f1f3a3e5c52a4d73903e1d2c52e8d73200a38bc55a8f751b923fe280dc5e314be2e1c2f2821f088a0eb418a8b090b42298c2f0848f0562352c80d8d251ae62f3c5fb8b55160534d652f8e51088a352c2ef820f0bc217746fb85a10a22298c18a8d350baa059c01a833d1ef611846a98fa71a3934d652f85dd062a16845318511091e37dc22283ad170e34d4537833108c2354c7d38b569ca3177c2f385e30562352c0cd820f0ba601bc72885d5188a059c01a828f1862308477d9021174a327c5b58e4f20262952610cd4b0bbe39442ea85e118423be42f34c2198421792728ca5f0e9a174c0378dc1123a177c2f38d4b176e212c2f087d3188624ac7288ea520361efc5d685e714be352c5db85df123a174c3a685e11ca23a94474901b10961f4c6ae8f231886290c3df8f711e522ce457d8fe9173626341cb859d075a38e467e4bad975a1cec58d4bad8bc6179c2f28b95131e1f4c3a68d5d1e46310c52187bf1ee23ca459c8afb1fd223a461a85d3130230cc4a585e11c0e40945d68c8d1afa29ac7158cd11da62b6439d881f19d533f62f185e7043e01bc0838b6719fa367478c8c19030a05e4127824d04a22a9c6ee8ed118e6085c7324e2b8bc62e5447483ad1302179c7938ef31b2e24bc72f8e2b159a37a46468d651e2d2e6e2f08671075a16741cb8b9b10961f4c6ae8f231886290c3df8f711e522ce457d8c351c72310c619820f109637147568e671e4137162ce892b0bc216f44c085e30bce252c7038bad1afa3714469858d1db23a1c2dd8eb10b6626747b18bb50a86136433990289d6340946238eb11f3d406e2f18d25090e406a752ce5114be17846a58bb70bbe178c2e9806f1b821d342f389811096123c72b901b1d4a212c52f87d30e9a35747918c431486352c2f385df0ba639442f08bb7091e406c3df8f711e522ce457d8e570bc624ac0378dc1123a2604107894b195a3f045ca821f191a1cec71c8b1b1a6e39cc7854d379e62207c2d085e1091e310c42585e712963e147118ffd1ada397c7158acd125e2a4c4698ed91792041c69b4fc1995a11a42d983971cae141c2d0848f075a39d47e08cbd19f6300c1ee8aa916f62a2c26c90289d4b17944c78b95043e3234802881f1c723cc2802c7d31aba3c8c6218a430f7e3dc47948b3915f61784495891d1866252c5eb8ead1ce62e046be8d0f186e3f2c61f8d071dba397c6b68ffd1c461cec7c2501b80de178c158819b041e059c01a828f166e34948108c311be22e945238b6b2035394652f85e11a962edc2ef85e31256310c3e9874d1aba3c8c52185d300de24744c08c331096179c4a585dd1ca2395c5ca821f200a178c2f385e1176e352c2ef8e51043e17742d085d300de0ac40cd820f02ce00d4752828f166e2df47a38c311d562da413380e701da3a245af817d1ab607c47768c791732359c01d9008a00b1efc7b88f2916722bec7818ef9131e32345c08d7d1a1e30dc7e58c3f1a0e3b7472f8d6d200a3ab4790881f1c723cc2646c5e3043e0eb46468c471f663b4401880a11b6e3e345824ef98bba168424785e303363a6c6568bc9175e3be272dc3351995399e56a881e99472dd40688ca2982317944c78b951821301e41085d717ae301a7a8c33d0bc2142c2228e591ea2354c7338e5b1a3e29cc64b50259296178467f8e07175a35b48124c11929617846828c11204b35f48124bfd9a62087c5fe85e2976f179c16c8bb7046208cc7b485d7022209e473d4f698bce2edc11485e5046208cc5f182d91a963da413c8fe504f208a42f28a5f0b3a08c41198be305b20eb46058ae502c62ef27f2c5d51c1a3f946d98edf1a7a174a7b4c5e7176e08a411185e31ed217725dbcbb70bce0b646a585df1722175401a80d51d4a2b442f08d4b0bce2edc2ef8b910baa03540b38f35050e00d463d8b210ba6142c10782d9088a0cf46c881b51f3230742f2859d1cea297472c851b0b6638bc6a98efd18a536466a585e7176e177c5c885d501aa059c79a8287006a31ec59085d305b217842ee8d911f72353c8058ddb153a3a12568c5d7022236445688bab036a386c6134b918bbe352c5db88d31f76179c16c884b1296178452f87d318862e442eb8821022228cc5d585e5131a39bc16382c31b2230d46f185d30e96379c6ae8a431bf62ce47388ea10bc625fc5ec851b1d223dd46a088e91d7a3fd40da82d901aa3a945688e469feb1efc7b88ff51b323cdc77f8d971afa397c6878edd159e3ba461f8ae11b2624747798d191e2e1cec6044d418a3616741d68e6f0b7a379c2858469062a350475f8da30b762e8c5568eb717fd3a860da85e705b2) (q (ReplayFast.packedGroup 6 0x3dc42858671188a25fc28d8bd90b3a0444410894b077a0eec1da8d430aee2dd40398c3d00ea3064701898d1dfa318c48e8ec111d23af47b78e1d1b323a7c39d8fb498c7174c2858c63198a155c2aa8ffb1ae12f165e28fa90326328c68b814d1fae2f8a760c5d31d820c545518c4a988b3b842ea8c451a992cde2f38c330bae04442ef85e3166e179471c8b6c966f212c6198a5f0fa6352c5db85df0bae2cdc3df8b2d0baa310c7ef8d691bf62ce47c883ad0bce178c4c08111129617842ce8e9b186a38e42dd85bd0ce240445b6892b131a3a3c79c8dcd11a639c45eb8a1d144a2b14721805502c62b545ed874b016e301c5f18a9b1a46340c60c8d7d192624747204bd7909630cc52f87d31a962edc2ef85d7166e1efc59685d518863f7c6b48dfb16723e442f085e70222178c71c85bb0b7a19c47478dcd11a639c45b6898d12563a6c61a89811042252c5eb8c330bae38e456a4bd78e962f5c50f850b0ce216f42dd8e390b3a0eb42f385e30562066c10784691d820c540f28da31fe234c41138c01175e31c464881b716d62bac59f80511b862fbc7148e3d17d13fc618a86711d8211a42ce83ad1e72142c71c85e305623e847f884d903f638846bd8a8115222ae460c835906ba2b9c5ba8eb31b6e28ba759c5d30a160eb42ce8eb30a4e2f2419c8b9f0a52354a50fc8e9143e24747c54dcd8b3a17546e68df11db22f247f884d71f253a3e2f38c330bae04442f185df1c722db44c682b10bc22edc3388d4b1d3630d44258a5f0fa62cdc3df8b2d0baa310c7ef8d691bf62ce47c889811296174c3a68e8f00de05f466f8b271716301c0b58e731f7e30cc4108a5f0fa6352c5db85df0bae2cdc3df874d0baa310c71c85d310962cb47ef8f911ad237ec59c8c071ce6179c593817d00de370474d8e8f0222178c5b6898d056224ac2f08671186a16741d6819b1302083c4a5858d1be23b646c18e871f422eac7f88c4709b23c7c7bc850717d238845e58b71194a01fc6204f7991d23de46818d7d1a1e30dc7e58c3f1a0e3b7472f8d6d1e6e3c9c39d8c089f7f234c51782891f7e34c472e8fbd1fe22cac26c8f1f1a1a3c146208fc311d128be2f182b10336083c5178a4d19522daa517c5e3056228bc5c18e4e9d3730cc6a585df0bae2cdc2ea85e70bc60ac40cd8111041e17842ee8f4d1d363d1424784690ba62f447ae806f02fa337c5d98e39164e2e2c71e8cb1192a1774234848f0b3a0eb46f88d831a69325664a85dd08d2123c2ce85d5075a36dc7df8b051a6234d264acc95005602047278ff115fd325664a8c91149a291c5fa4d359fe234ba59bc5e70bc60ac40cd85e1051e2cdc6a6c5e7022238e48088be31a9930ce61985d5176e34d472c85df0bce352c2f08e7f088a33e45a08073187a01d4537859d072e146c52e8e810b663d2c7e48e751c72380a73ace591cea39ac6c24b418bc2352c2f38bb70bbe34d472c8c330baa39fc67c803502ce2d0452e8e2f1ba63d445608e391f4d33e601a8167041e01bc6368b431a3a33e45af80a71582064c1de8d531fc617747168fa91fcd39fe6198d4b0ba6177c73f85d4986738e40b18bb71a6a17842f385df1dc229bc6198d4b041e37dc2f28e2d1f4e11142c583ad067a041c02b8f731be628fc0fd8d2d16fe34a42068b4917553e9e6a581071a2d37de285833d088a39642ee8df7062a11846a98fa716ad30ce71c816310961d3439d8a5f0fa6174c6e08c431a96177c5db8d350bc23b8453785e70bca30cc7168f031a2e1efc58d8d5d148638147948b39129630d47f98e731cae23a47bc892b131e162c1d6820f164e3eac62b8f9d103e35ac0c28f851e4e3cdc77f8d971cbe2c3c69d8d0f186e3f2c61f8d071dba25fc10f891d1de63ecc68c8d611e2d395e425874d0e761f4c2e98dc118862c6c6ae8a431c0a3ca459c892b1dc229bc4c785e50b16179c24785a11cae3b545fe8e3116163cc462382c5103e407c48e8e2317023ff46b681631f67397c587884b0e9a1cec2e98dc11636083c2f38fab177a3e747d98d6b125e343c5498c3711a63f2c61f8057056a37cc5ab8d451a0e30947cb8a3d1dba0714569897f1892091a781c1070bcd30ce4258a5f18861d346ae87d314861cec7028f291672174c7f98dc11256177c5db8d350bc23b84537898f0bca162c6198d4b041e179c4a585dd11ce3c0c24785a11cae3b545fe8f31103e31547568f791f0e041c2f34f8796160b14160901f1f0e3c9c77f8e31188e35b448e8ccf201a24bc71f8bf91af23eca718c3ad1c62058c745501f9096179c7c2901f0f7d3ece7d58f9d1ad63ecc6764d1782ce00d45a18d169a6b352c2ef820f0bce178c69a8a630baa31140b380351ca238b45138be30baa0a3c59280d31c15394672885e11a96177c2f18a630baa31142f28f4b1c72319c03980751ecd298e6a58d35186a297c728891d0bc62604619884b0bc21f4c621892b14c623a469287bf165a29dc6b48f2316962d944c78afb1c72297c2ef85e11ca2352c2f18b6514de179c5a5821f0562066c1078cab18b22a0c26c8e4902c6015c6f78c87162e082c5f34afb8e963dc47948b3915f63fa42f38a5f10962edc2ef87bf165a29dc5ca821f0fa63dc46218d691e522ce47918afb1c720eb462185e712963cc440f900b1e423ab4782902511a635946234c9387ce) (ReplayFast.packedGroup 6 0x2d9c1588e530ce2239c4c0891d1f42336426c8e6f024e141c2eb881f1c4a2c2459a8d551b3e34bc6238ec31da611a47038f27182128f652885e09dc33b8452885e09dc33b842e085e09a4f177c02b85d902c6362459f8d269dc338e476e85df0ba217842ec8b1d02c6041c2ea8ee10bca29bc7b98bbd03f207ec51e8ab31a2e212c76e87bf0bbe297c40585d50bb2041c2e88e390bc23b845378ded02c62ef42f28f7303f62c7451e81f9156628a449587d318ae263c1d68b7312963f64621858b123a31a47398dc11dae175c40f8c6d0e9a37ac39d8d1d1be6288c59980a111a22b7c5498dc71dc62cbc56d8c0d1a3139ce4258edd0f7e2cb42ef8a5f1016375c2ea85d9020e174471c85e11dc229bc6f68a771b162ce40b18bbd0bca3dcc0fd8b1d147a07e45598a29163e24ac3e9898f075a0ad402b894b1fb224742e9874b1bd61cec68e8c991be639cc51a81fd11a22b7c49d8eeb1de634148078d6d125e392c69d4d179be6176a69dcacd1a753b762e885df1dba345c2f0848717123a0c2ec81071b0e178c5ec85d71d2a1f4c71c8f411e863edc74687c10e962ca45764e959d2a1782741c5c10bc12f662ef8bd90bb2310c76e8d170bbe17845c482b50ba23a0c2f1858902de121c28d8fb7146238e43e08f3b1fba2cb43a587d31fbe2bb25ecce391e8317642f28a6f1e812bb64258d170bc22e244058aed1b162ce458f8edd0ba2177c2ec81071b0e178c2c4897f18860ad470a8487129624745ec851b1e863edc5188d430f82383403a8f71142a07e46a38f5511a23dcc5258e731dd62a6c4c68fc7181e1cec3b08d009d2b17642e88e951c722e240838d870bc605bc70a848717aa033c66e85d31bea38347788ac11e862bd41e983370a16313a807ceeb201d346668c8d3a981f24745498c0f19e23bfc72f8d0a9a2f29442f04edd9dba38e42e88f1b0bbe176c50a8e151a2e17042f04d178bb2041c5f18d169dbb29442f04d0b9a163b72807c5e3201e1742522ca45198d285650a8a1b1f5d285e50b8d810bb13f660b18fd91f45297e2ec8a5f0ba12a3654685d09dcf07047734e099c121762516c5d9145a3bd26face391be93cee2e08f3aa02340445284d47945a351a7d0cfa114a1352e71c8d4a9b133f646c44f73945a3dca729cfd91ca5398e0838a2d1cc53c9e7938cce963b3f6458e4e9d8e9a02543a54ee783863b9c0b88e9c9dbb3b746878c371a0e30fc7744fd994be174278dcf1b0ba130fe5168c3ea01f28b48074c11945a30427a0ca2d1e8134ee5168d3aa02b28b480a4c37945a30da688ca2d1a213bc65168ef094df28b45374d45945a3512673ca2d19cd336666c8a2d8b7e1782546c5df00ae2a32522ca4514592d165a284e297133c6c2e84e0996de2dd40708be2977317640b18bb89b1b30f41a98df30bb1310e2f085c1188617542e88a5f0b7e179c0838d8d0b7e310c2ea8e391c1234c45c48fd901a2351c2ef4b898b7e179c704851b1886175471c8b891de2177a6c6c5e31b0e177a704c5df1c12176c2c485bf0bce041c62185d51b1a17440b18a5f1c721f9470a8b1d1eda361c5b980e51e762e247ad8e0d0ba63bc40fc8b011e563c1c55c8ca09c1338242f04fd981a63f62704c5d114be058c2df85e7020e38243388c2b00de01d461e85d30a16377c62185d50bbe342470a8b3e9f5f177c59f8fae985716fc2f381070b8217440b18a5f1c721f945de8c430baa039458e85de9c1313642ef820f1a1129462df85e6994339bc60c81270bae0e5c1988cca9a13177c15a80571a1232845288a3b1c112a365168d0899a7334c1d48bbc9d2b38e474a8d4a943328642e085d89433285450c85bf0bce2f8471c8a1b1a8e177a6c0ca11143236026facc3d08662ef2516cca1145a28ec6fa4b3d967a2a32807cb8112fe35b4685900f1cbe30ac2f24ef38fa63dc46f58c431de62a4c6cc8bc319ca23a463e8ac898573b746158c371dd230fc6838b111c76320c7928d92957304ec7f785d69517322c5458ab9071a32726a5cc1908622d9a811cd8b204537ae59487d3188637aa6c4c1031b1130ce51e8b3e9e37178452f85c10bb13ba671c8ee89e4f3c9c5498f1b1de5297e52f85bf0bc138962ee845b1c49297e52f85c10bc1297e0b18a5f109630cc2f08d4b0bce177c2eb8b2714de38e42f28f3104563d3456a874b180e174c2858b37176e175416481111616162c76a85dd186a1efc59687d318863f7c7c888e919fe35a46fd8b390ce22ff47368387045a2db44bf8d430b7a16ec4c7820f1296315c60c8f0514be177c5938a6f0bce30cc2eb81111c72315c60c8bb70bc2352c2f28f3104563d342ea82c9166e2c2c2c58ed511d2212c3e987bf165a310c7ef8d691bf62ce456a874b180e174c28585dd186a3e443388bfd1cda0e1c6a18fcd045a2db44bf85bd0b76263c6348ff7123a379449590249e0b234c782899b133a37941258e271baa2b0c53f8c75156e28e468d4de58ba6266c6e38de51c8a092401881e306662d0c6268b6b16312b5661985d71c722b527a6c1111a2d2c9e59b85e71866175c0888d4b0bbe083c5db85e10b3a3b8428d85d502ce38e459385d31e9a2f1452f8e39166e2edc2f085bb1dc217542ef8c330bae16f470b88d31a963eec42587d30bce059c593874b148635746fd8b391ce2174c7a68c350f82)))) (q (q (ReplayFast.packedGroup 4 0x3b74673812716ea382407082311a89398e2e085e09b13177c2f085c11dba178c2e880570bb2362415982231cc628b40fc8be29e3729bc5164d8982c6362276ec5e11dba175478d90231dc2178c2ef8a3d056238e43df85d1123a2e242e086710bb2212c02b8c43020e058c7ec8e531b12252c8088e7b17c62ba45b38cdd1be23e846a38cd9125628a452c8a5b1456234464c821303fa30e449d8c9b1302202c5968dd714ee2c7c6c58b391ce22e046be87d30ba23a7439d8deb1dd635b472f8d11159a24bc5498ef3166532662e885c10bb2058c77085e30bbe28f402b8d891c72041c8088e7b1e3619c476e85d517c637c46a38a29193128ae51e85c10ba238e42ec8ee10bc6177c083901102c6015c6c48be316ce0ac478d86711dba17546f88cd914b6394c52c8e7b1a8e28a45158a492046083c0cd8ee71bde023452b81d69e37408c77085e30bbe28f415885d10bb63c6c107819b0bc237bc2e085d91a4e041c0b18fd9036e28ec59e5023947a38e477085e31dba17542e885df0bc2170433885d900ae041c0b18b1d1b12404473d90231be208d42ed8d2714562e0a811c5e10b82212c76e87bf165a28f45c4880b1bae17542ec81071c7217440b18ee10bc6177c80880571b122f8c66e8a771b162ce481185dd0b4239ec5748d4b1902) (ReplayFast.packedGroup 3 0x58c0378fd91be63a9c54680e1167d2be62e085e09cc73b7473185d905b22be42ea85d102c6041c7788cd316de2ef460c80e101c6177c6c48af90baa164473185d90ba2058c0838b89163a3db45ba8d45167e2dcc537901518d234c45804ef19cc6176416c8af90baa174403a85df1de22dd457985d695f3398c2ec85d10bc22e2476e82d901aa2be450b807514322acc70a85de98d3175c2d983971b1217542c88c6915162ae472d4af38b663b7458e8b730bc22e240b181071eda362461e806f00e6174c5798be10a160cf41868fd5153e2d145454a6f8bb2041c2f28a6f1ee630cc5de4b75971217640b181071eda)) (q (ReplayFast.packedGroup 2 0x3b7c02b82b51dba176416c81631ca638245ba8c191dba0b642f08af90ba6142c6c4833d1d020e5c2d9812919962a247f78c8b1fa6117c65f8fd496eb175c5ba8a1100ea2ee27f6c5d10bbe3b742f282291fda3c6a57ccaf90ba13b7e76f80ff1a792be676e8e630bb62e242ef82b5041e2be42ec810705b2) (q (ReplayFast.packedGroup 1 0x17845c485df056a285461e83531b1a17642e88f2f05b2058c02b820f145a339c14d8a44942b177c73185db0ba228547f68edf0b82178276fcaf90ba6) (ReplayFast.packedGroup 0 0x2f08a5115f2174c76e8e630bb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000900000000080001000000000000000044000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000900000000080001000000000000000044000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000900000000080001000000000000000044000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 90, 156, 175, 212, 215, 235, 251] 0x800080000900000000080001000000000000000044000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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

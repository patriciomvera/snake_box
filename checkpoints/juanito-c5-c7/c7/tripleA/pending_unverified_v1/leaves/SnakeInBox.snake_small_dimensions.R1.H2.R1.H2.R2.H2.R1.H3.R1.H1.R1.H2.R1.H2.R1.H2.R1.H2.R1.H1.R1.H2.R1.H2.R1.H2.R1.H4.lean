import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x124e42274)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021f43c841) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x1776e72a2)) (leaf 0x43)) (.fork (leaf 0x1762dc59833) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1428d4)) (leaf 0x112a23)) (.fork (leaf 0x1c62cc538a3) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf216424819) (leaf 0x119882)) (.fork (leaf 0x1aa33462885) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1306594b0)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13a25442815) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x14226410819)) (.fork (leaf 0x1f22e45a899) (leaf 0xfddf425e)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x156ea6290)) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x129822))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xbbd70238)) (.fork (leaf 0x1f637c6d8d3) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 41 1 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 98 [102, 106, 66] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 109 [111, 105, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13c8c8)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x113189) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x18c7112ae)) (leaf 0x11221404805)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x14c69128a)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2a452885) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xb65652c8)) (.fork (leaf 0x1e2384688cd) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13f8ce)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ce38c33863)) (.fork (leaf 0x1822fc5b89f) (leaf 0x104e02262)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x165ec4298)) (leaf 0x2023f47c8e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x11e80c)) (.fork (leaf 0x1c23746c8a1) (leaf 0x11de34466))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 104 [102, 112, 120] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 112 [110, 108, 80] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x128649276)) (leaf 0x1e23a454869)) (.fork (leaf 0x15222443885) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1548f8)) (leaf 0x7f07e)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x146685286)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16a29451885) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11a804)) (.fork (leaf 0x1d63346588b) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x13365f4bc)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x16e25c43817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1021e420839)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1015fb260)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1762b45582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021e434839) (leaf 0x11d88a)) (.fork (leaf 0x1fa3746689d) (leaf 0x11a62d26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 110 [102, 126, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x12de54278)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1422444788d) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x2bb)) (leaf 0x19e23c2780f)) (.fork (leaf 0x1f23045c8b7) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x14785e)) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x15229c51827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1ee37c6b8d3) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13ae6e280)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c230450899) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23a4588a9)) (.fork (leaf 0x400608bc1702c050040) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x16ced229c)) (leaf 0x2023c4708c1)) (.fork (leaf 0x1822c454831) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc458123c)) (.fork (leaf 0x1ea3b4728e3) (leaf 0x12163b272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(start h 5 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 107 [105, 111, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 53 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 5 6 (by decide))⟩,⟨(up h 114 [113, 118, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x126645274)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18a2944a885) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x153876)) (leaf 0x78070)) (.fork (leaf 0x16a2944a835) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x143856)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13165b4b4)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x10e195) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x15229c14827)) (.fork (leaf 0x1f23045c899) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15b6af55c)) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xbcd722e2)) (.fork (leaf 0x1fa3846e8d5) (leaf 0x118e2a26c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 55 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 48 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 110 [112, 106, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12ce52278)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2344280d) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x2b3)) (leaf 0xba1340e80d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1468dc)) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1ca2b452885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb7567236)) (.fork (leaf 0x1ea35469895) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x13866927e)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x12581a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x19a31446885)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1696cb29a)) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622b454831) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0xc2d7e23c)) (.fork (leaf 0x400708de1b834050060) (leaf 0x11fe38270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(start h 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 106 [105, 122, 74] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 5 3 (by decide))⟩,⟨(low h 112 [111, 110, 104, 128, 80, 48] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12964b494)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1922a44c889) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1857032aa)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x17e2dc59897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x14968b288)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15a2a452825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb45612c0)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1346614c0)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1035ff260)))) (.fork (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1626bd296)) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0xbfd7823a)) (.fork (leaf 0x1fe3846f8d7) (leaf 0x11c63126e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 60 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 4 4 (by decide))⟩,⟨(up h 111 [112, 107, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12f65727a)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744a893) (leaf 0x123816))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45a899) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x153ea053e)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a453827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x11c808)) (.fork (leaf 0x1f23846c8c9) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13e6754e8)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1c62ac528a3) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1e23b4688cd)) (.fork (leaf 0x400608be1782e0580a0) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1706d95b0)) (leaf 0x5a034)) (.fork (leaf 0x16e2d459833) (leaf 0x12c828))) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0xc6585308)) (.fork (leaf 0x1ee3bc738e3) (leaf 0x12363f272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 108 [112, 100, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 54 7 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(prev h 6 3 (by decide))⟩,⟨(up h 115 [113, 119, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x125643274)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x12a23444885) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1528f4)) (leaf 0x64048)) (.fork (leaf 0x1ea2d459895) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14267d284)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1c62ac51883) (leaf 0x12689c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb0d5a2b2)) (.fork (leaf 0x19a31442845) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x130e5a4b2)) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1aa2d44a885) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1422741081d)) (.fork (leaf 0x1822e454899) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x157ea8290)) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xbc571238)) (.fork (leaf 0x1fa3846e8db) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [96, 84, 76] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 3 4 (by decide))⟩,⟨(up h 110 [109, 112, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12c651278)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15a23445885) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x158900)) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x14d69328a)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11b806)) (.fork (leaf 0x1e238468851) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13766727e)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1021fc3c877)) (.fork (leaf 0x1822fc5b83f) (leaf 0x105603404)))) (.fork (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14d8ea)) (leaf 0x2023f4788e1)) (.fork (leaf 0x1de2fc5788f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0xc1d7c23c)) (.fork (leaf 0x1c2364688a1) (leaf 0x11ee36270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 104 [112, 120, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 5 1 (by decide))⟩,⟨(up h 112 [108, 104, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x128e4a276)) (leaf 0x1f23a454869)) (.fork (leaf 0x1922a444885) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x15587a)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1448d8)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2a452885) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb3d60234)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x133e604be)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1422744d895) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x19231c24847)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x14b8e6)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2944682d) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x1f22043c839) (leaf 0xbed7623a)) (.fork (leaf 0x1fe3846f8db) (leaf 0x11b62f26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 1 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 4 2 (by decide))⟩,⟨(up h 111 [112, 109, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x13d84a)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625c4a893) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x2bf)) (leaf 0x420740c815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x15369f28e)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16e2a453887) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1f23846c8d7) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13be70280)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1c230450821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x400608be1782c050040) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x14f8ee)) (leaf 0x4e01c)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xc4d82302)) (.fork (leaf 0x1de3a4738e3) (leaf 0x12263d272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(start h 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 108 [107, 112, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 96 [95, 94, 88, 80, 128, 32] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 115 [116, 113, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13b846)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x14e23c44887) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e6f52a6)) (leaf 0xf3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x145683286)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x19e3346584b) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x13e8cc)) (leaf 0x1e23b4688b1)) (.fork (leaf 0x16e25c49817) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x820fc1c837)) (.fork (leaf 0x17e2ec598ab) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14a8e4)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2ac5182b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xbdd742e6)) (.fork (leaf 0x1fa3846e89d) (leaf 0x1378be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 58 7 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 110 [112, 126, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12d653278)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2344280d) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x2b7)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1822e45b8a9) (leaf 0xfadee3da)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x15069928c)) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d452885) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xb8569236)) (.fork (leaf 0x1ee3646b8d3) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1408d0)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c23045089d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1d232454889)) (.fork (leaf 0x1171bf) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x14e8ec)) (leaf 0x2023e4788c1)) (.fork (leaf 0x1e22c456831) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0xc3d8023c)) (.fork (leaf 0x1d639471863) (leaf 0x139842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(start h 3 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 45 6 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 107 [108, 105, 123] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(bitC h 30 1 5 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 5 5 (by decide))⟩,⟨(up h 113 [114, 117, 49] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x12a64d498)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1922a444809) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x188f0a2ac)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14585a)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb55632c4)) (.fork (leaf 0x1c2344668c9) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x134e624c2)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1422744681d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1b634c2d853)) (.fork (leaf 0x1822fc5d83f) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x14c8e8)) (leaf 0x2023fc788e1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1c237c6c8a1) (leaf 0x11d633270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 61 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 112 [111, 108, 80] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x12fe584ae)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x16a2644a885) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x13225c0c817)) (.fork (leaf 0x1822e45a839) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1546a1540)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16e29c51827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xbad6e238)) (.fork (leaf 0x1f23846c899) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x13f6774ec)) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1c629451883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023e4788e9)) (.fork (leaf 0x19a32462845) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x173ee02a0)) (leaf 0x5d03a)) (.fork (leaf 0x1762d459893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0xc758730c)) (.fork (leaf 0x1f23c4748e7) (leaf 0x13a8c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 108 [112, 124, 76] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 40 7 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 116 [115, 120, 124] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x124e42482)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1021e430841) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x152874)) (leaf 0xc3)) (.fork (leaf 0x16a2cc52895) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x141e7c284)) (leaf 0x1181f7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb0559232)) (.fork (leaf 0x1ca33462885) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x130e5a27a)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1aa2d44e895) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x105147) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45a839) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1576a7290)) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xbbd702de)) (.fork (leaf 0x1f636c698cb) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 57 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 98 [102, 114, 66] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 109 [105, 101, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x12be50278)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15623c4688b) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x158880)) (leaf 0x11e21c07807)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x14ce9228a)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b452885) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb6d662ca)) (.fork (leaf 0x1e2384688c9) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x136e6627e)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1d638c35863)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x14d86a)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x11e88c)) (.fork (leaf 0x1c2374688a1) (leaf 0x11e635270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 104 [100, 112, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 112 [110, 104, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x128649490)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x15226444885) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x181efc2a8)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xf6de625a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x144858)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11a884)) (.fork (leaf 0x19a32c4584b) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x133e6027c)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124898))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xa213424845)) (.fork (leaf 0x17e2ec5583b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14b866)) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d62b45582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xbe57523a)) (.fork (leaf 0x1fa3744e85d) (leaf 0x11ae2e26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 59 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 101 [102, 69, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 4 1 (by decide))⟩,⟨(up h 110 [126, 78, 46] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x12de544a6)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1a22844888f) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x2bd)) (leaf 0x1a624c29813)) (.fork (leaf 0x1722dc54899) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1478de)) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16e2bc548a7) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xb956b2d4)) (.fork (leaf 0x1be35c69897) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13b66f280)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c230450891) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x400608be1702c050040) (leaf 0x108609264)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x14f86e)) (leaf 0x42004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xc4581300)) (.fork (leaf 0x1da394718a5) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(start h 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 107 [105, 111, 75] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(low h 96 [95, 92, 88, 80, 128, 32] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 114 [113, 118, 82] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x126e46274)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x12e23c44887) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1538f6)) (leaf 0x73)) (.fork (leaf 0x1ea2d44a835) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1438d6)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15229451885) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (.fork (leaf 0x1d633c668cb) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x13e84c)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x114195) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1f22e454899) (leaf 0x1005f925e)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x14a864)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1762b4558a3) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x106a0b) (leaf 0xbd5732e4)) (.fork (leaf 0x1fa3846e8cd) (leaf 0x13783e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 58 1 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 110 [112, 102, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19a2b446885) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x2b5)) (leaf 0x12223c0880f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x14fe9828c)) (leaf 0x10d1fb)) (.fork (leaf 0x15a29442825) (leaf 0x128820))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb7d68236)) (.fork (leaf 0x1be3646b8d3) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x140850)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c23045089f) (leaf 0x12589a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x16a2944a885)) (.fork (leaf 0x37c3f85f8ba16c2b84f03e) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x14e86c)) (leaf 0x2023e4788e1)) (.fork (leaf 0x1e2304588ad) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0xc357f2fc)) (.fork (leaf 0x400708de1b836068060) (leaf 0x11fe3846e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(start h 2 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 60 1 0 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 107 [108, 105, 111] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 95 [93, 91, 87, 79, 127, 31] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 5 4 (by decide))⟩,⟨(low h 112 [111, 110, 108, 104, 128, 48] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x129e4c496)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x15687c)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x149e8c288)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x16a2a452885) (leaf 0x12781e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb4d622c2)) (.fork (leaf 0x1e2384688cf) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x134e6227c)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744a81d) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x14c868)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0xc057923a)) (.fork (leaf 0x1c237c6b85f) (leaf 0x138840))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 61 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 104 [103, 112, 120] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 5 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 4 5 (by decide))⟩,⟨(up h 111 [112, 107, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12fe5827a)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a25449885) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x720dc0c817)) (.fork (leaf 0x1f23045c8b5) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1546a128e)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ce2a453827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x11c888)) (.fork (leaf 0x1c236464859) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13ee764ea)) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c62cc528a3) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023e4708d9)) (.fork (leaf 0x19a32462885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x150870)) (leaf 0x5b036)) (.fork (leaf 0x1762d4598a3) (leaf 0xf35df258))) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0xc6d8630a)) (.fork (leaf 0x1de39c718a7) (leaf 0x13a844))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 108 [112, 100, 44] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 40 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(prev h 6 4 (by decide))⟩,⟨(up h 115 [113, 119, 83] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x125e44274)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a25444885) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17aeee2a4)) (leaf 0x6604c)) (.fork (leaf 0x1ea2d452895) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x142e7e284)) (leaf 0x1f23dc748d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x1d236464849) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x114a27)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1c628c31823)) (.fork (leaf 0x1f23045c8a9) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15aeae55a)) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xbc5712e0)) (.fork (leaf 0x1fa3746d89d) (leaf 0x11862926c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 100 [108, 116, 36] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 92 [96, 84, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 48 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 110 [109, 126, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12c6514a0)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15a27446885) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x18ff182b0)) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x14685c)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a2b452825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x11b886)) (.fork (leaf 0x1ae34c49853) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x137e6827e)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x15229444885)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x168eca29a)) (leaf 0x2023f4788c1)) (.fork (leaf 0x1822c4568a9) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0xc257d23c)) (.fork (leaf 0x400708dc1b034050060) (leaf 0x11f637270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 105 [107, 73, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 5 2 (by decide))⟩,⟨(low h 112 [110, 108, 104, 128, 80, 48] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x128e4a492)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15222442809) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1558fa)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x17e2dc598a7) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x148e8a288)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb4561234)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x13466127c)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1422744d88d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213424811) (leaf 0x19a32c2684b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x161ebc296)) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xbf57723a)) (.fork (leaf 0x1c237c6d85f) (leaf 0x11be3026e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 60 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 111 [112, 109, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x13d8ca)) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a62cc4a893) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x63e)) (leaf 0x1322540c815)) (.fork (leaf 0x1822e45a8a9) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x153ea028e)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xba56d2d8)) (.fork (leaf 0x1f23846c8d5) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13be704de)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c629c528a3) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1e23a4688c9)) (.fork (leaf 0x400608be1782e058040) (leaf 0x108e0a412)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1706d929e)) (leaf 0x5602c)) (.fork (leaf 0x16e2d459893) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xc5d84306)) (.fork (leaf 0x1ee3a4738e3) (leaf 0x122e3e272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(finish h)⟩,(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 46 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 108 [106, 112, 124] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 6 2 (by decide))⟩,⟨(up h 115 [116, 113, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x13b8c6)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x18e23c44887) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x154878)) (leaf 0x7c078)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x145e84286)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x15a29451885) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc)) (.fork (leaf 0x1b63346584b) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13365f27c)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16e27c4b817) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10614b) (leaf 0xf21dc1c837)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15e6b5294)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x11d80a)) (.fork (leaf 0x1fa3846e85d) (leaf 0x119e2c26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 101 [102, 109, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 110 [112, 126, 46] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x12d6534a4)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a2744680d) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x2b9)) (leaf 0x15e23c1780f)) (.fork (leaf 0x1822e45b899) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x150e9a28c)) (leaf 0x1121fb)) (.fork (leaf 0x16e2a4538a3) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xb85692d0)) (.fork (leaf 0x1b235c69897) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x13a66d280)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1822844e821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1722dc548a7)) (.fork (leaf 0x118a2f) (leaf 0x132834)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x16c6d129c)) (leaf 0x2023e4708c1)) (.fork (leaf 0x1e2304588a9) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xc3d802fe)) (.fork (leaf 0x1da3a4728e3) (leaf 0x120e3a272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(start h 4 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 45 7 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 107 [108, 105, 75] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(conC h 11 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 53 6 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 114 [113, 116, 118] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x13c848)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1578fe)) (leaf 0x10a20c02803)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1458da)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2a452825) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb5d642c6)) (.fork (leaf 0x1e2344668c9) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13f84e)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ca38c32863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1656c3298)) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0xc157b2f4)) (.fork (leaf 0x1c23746c8d1) (leaf 0x11de34270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 112 [110, 108, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13065927a)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16a2744a885) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce12423807) (leaf 0x820e410819)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x148860)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xbb56f238)) (.fork (leaf 0x1f23846c859) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x142854)) (leaf 0x1111f7)) (.fork (leaf 0x1c62ac538a3) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x119802)) (.fork (leaf 0x19231442845) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0x151872)) (leaf 0x60040)) (.fork (leaf 0x1762d459833) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0xc7d8830e)) (.fork (leaf 0x1e23a4738a9) (leaf 0x124641274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 108 [112, 124, 44] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 116 [115, 120, 84] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x280436249cf939e1a9a52dc9cf0d4929664e786a294af273c3504a55939e1a7a501ca030d29294e501869293ff27fc33c4a5193fe19da4fdc9fb0c89293e4fd8642942b28543144a4d942a189a4eac9d50c31292e4ea8616927724ec3044a499276181a4fbc9f70bf1283e50785e6948f283c2f249cb93961752522c9cb0ba527f64fe85aa948727f42d449f393e61662520c9f30b2d28fe4948582947b14342544a3b8a1a11f251cc50d08f528de280814c946b14040a04a338a160362518c50b01ad28be1bb84fe945b00542794a2b85260c32514c50f0676289e2308490944b143c1a08a2388c21222510c46d0915287e15882bb138d2876282812d02aa051250dc50507420e94283812d0289286628483a1086a114250bc0cb018924e607284f893a7217c4e9886093a31cf44e8873e940727fc33e8a031271284602e805f09f6270412989d9138527fe4fd89ff1421280e4ff8a030c9927ee50a89fb0c5527fe4fd89ff0c5d285631186251427014427a824100aa13ca508c6490cba197c4fa864293f727ec4ea861a93f727ec49d860a93f727dc4fd85fa93ef283c4fb85e8941f17842f18a09941213d4114822f09e600dc27b4a09806600ec279822d09ed28165008a050d9d280636089d70d8528165028a0313fe1af43558a0d14021984325864d0c7218b403086229403273c50289f713f624ec4ff89d50d7a283435f86a714161a4c33d8a010bd217ec504860b0c3618ba506c6ad0d5615043294a0b8d5a1aac34185450d0928264fb89fb1276275435686ab0cf619f4334866b0cba192450085e90bf6182c30d862b0c46189403b825509e9280633586690d5a1aac2f085e300f2095c27a4a05939e281435449cf8d36273c34e4a05940a27fc50186970d321a0c3428a010c5a193449c867b140f19a42a1866a927324e43304a018d0a1a0c31185390c49280e4ff8a030c6527fe4ff89d50c3927fe4ff893b0c1927fe4fd89ff0bf928164fb8a0493f727dc4fd85ea93ef27dc4e585d693ef27dc4fe89f30b82170c2dc85bb0b56165c2c885210b25281650289fb13fe280c4ea893b0d0224e4330867f0cd619a42f585fd0c1a1874319864d0c5a18bc31186250c36182c2fd85e90bc2178c03d825909e924e650189f7139627ec4ff893b13aa27d449c89f90c62170432585d70cc617ac32385fd0c5a183430e4a039406275430f4a03940624ec3074a0393fe280c2ff49ff93f627fc2f749fb93f6272c2ec49fb93ee27ec2e349f793fa27dc2d649fd8b4a27242d349f993f2194a502ca0513aa24ec50189ff139627ec33286670ca627d432589390c62187c30785ff0bde17642e289f98b7214942dd49398ca6188c29b862493eb194c31c853d0c75281650289ff1406275449d89cb13ee193c32886390c7627d42ec85ef0bfe183c30f86310c66188c30e860d0bfa17ac2eb89390b5a170403185b89273169449c85a693eb27ec4fb85c50b8e16ec2d689670b4d281650289d51276280c4ff89cb13f627dc4f986350c6e188c30f860f0bfe17b42f785e10bb217142e385b90b5e003c2c8859693ff272c4ff85da9397173c4e585d0940b2754502862093ab184c4ea8614940b24ec50286109277180c4e68604940b280c50286009407280c4ff85f10be617842ed85cf12761742502ca05140617d2502ca0513ea177a502ca0513f21732502ca0513fa16da502ca051402168a502c9351266163a501c9f513fe17724fac9f913ea172a4fcc9fd13f216d24feca0113fa1682500c933126216324ffc9f513f617224fac9f913ea16ca4fcc9fd13f2167a4fec931125e162a4fdc9f513ee16c24fac9f913ea16724fcc92f125a16224fbc9f513e6166a4fac92d1256161a4f9c92b125216124f8c9010a1623fa4f2c9e50ff127be4f287f693db27943fa49eb93ca1fca4f4c9e50fe1279e3f789e58a021fb24f1c0090ac6002a4f0c0090ac2002a4efc0090abe002a4eec0050aba001a4edc0050ab6001a4ecc0050ab2001a4ebc0090a8e002a4eac0050a66001a4e9c0010a62000a4e8c0010a5e000a4e7c0010a5a000a4e6c0010a56000a4e5c0010a4e000a4e4c0010a46000a4e3c50d0a0614724e2c50b0a02146a4e1c5030a1a14624e0c5010a16145a4dfc425001526f6211800a9377108400549b9883e002a4dbc41d001526d620d800a9367106400549b1882e002a4d7c3fb001526b61fc800a93570fdc00549a987ea002a4d3c3f3001526961f8800a93470fbc00549a180160fb4004499f8786001a4cec3c1000d266e1d9800693330ec40034997875e001a4cac3ad000d264e1d5800693230ea4003498f800e0e9c002498d85ca000a4c5c2e3000526261708002930f0a1400549858506002a4c1c2810015260613f800a92ff09f4005497d84f6002a4bdc279001525e613b800a92ef09a40014975846e001a4b9c235000d25c6119800292df08c4001496d8446000a4b5c20f000525a6106800292cf082c0014965831600124b1c189000925860c3800492bf05c4002495d82de00124adc16d000925660b5800492af05a4002495582ce00124a9c163000925460b08004929f057c002494d800a0574003494b800a056c003494982a600024a3c0930011251602280049287010c00249418082001249fc03f000924f60158000927700a40004939802e) (q (ReplayFast.packedGroup 6 0x2cec2068450972b10345c9c2ef057d2e462288508971f13e418889750619280e27b89cb05b225ec5014b8987a22e225c6c9af138d2e2e06484f6971310bc25f4b879302271a5c2c42f0a0d2e0e14d8293053e13cc27b802f018d2e0655082c894a70bd41894a039376271a520c40715f92c7e1d0850700622c7a4f9c2f306252c7e1d08b1f025a141a4fac11506d213ea506c4f908c2143a4e7c2ed0a11272e16b84f6941f13dc16582da941701d44e049f993f21962502ca051403280450589fb142a275449d89f7141e272c4fe85bf0b72273c35c86ab149e019431c4a0b941627fc4e786b9141a1962505c9cf0d76296c35c8a0b0d1d27e64fc89f5149e196a4fcc9f913fa16fc4e58a0f13ee24ec4ea8a1513ea18fa4fec9fd13e628fc2c0857f1482164428f8592939f273c5018a510cd619a452986830a861a125bfcb7f09ee1d3c174874c96ff1d3459d874e96fb2b3c3cc4b7b96f613f45be84ff0f9a044c3e54b7b96f614443e683670f952df63e68b2b0f952dee3e68b290f952de643f89d911012dde5bb8507079622a25bbcb7709ea22a40d088a696ef22a41e988a693bf232c4ef88cc96eb2374284841111b52dce47189e311c92ae648a891715722dc625284fc9573245c58e891496cb240c5b2850f157224125b2c90308c624125afc90912162d7c516ca2d0a212d7e5af8b650a1d2dbe3fd837d0ff92db62a781d696232c4427b4b6b825213fa5b4c0ef09f52c461738b1093bb27744e14b6785f2035427d4b65921207144854b63862613e25b0c91f12412bd604c8af509f12d7e4848a9712152d7608584fc96b704fc2894b59861e08241884b57861e0c44509856b15012d5659b857108b12d4e284840d168d2d4637182b90dc92d3e2848411168d2d360c6819313812d2e079840d0a1d2d264e58a0e968f115c2844b3d89ea00bc59e4b458ff60e143fe4b0b96162cda59ccb3916692d0e27a8b03010a01645984b0b82b2142458585049683282401c8b34967f00c459ec05716052cee06682f109fd2ce6283856907312cde22a8508966b0e5c2834b27899a1442595cb2b164d2cce27c846114552bce14d8af2966301b403889c0965f10d41d08454965b0e2c1c885149657046c1ae84fc9653045c08e84ff164f0d9427d4b2580720202591c4e7086212d24c9c3e913260f9a590c4f5010614d40424a2d945a11e427d4b1f87420e940a885069617115c2bb8454945713e419b8a2a95130f345444a7f94fe06cc5858450963b12740f085109637109c25d4b198a1e103454b849095af04cc09b85050a0e103c56b4b178922143a516ca97038e143a4a2c08909e924fe279893f128a00745164b158912143a589cafd15ee2a12588c29305ad2c3e17982f9161b042427e4a1789ee026c50b4af1941200c4578850696170e842834b09814602942798213057d2c1e2838155025a0542582c50f08161222581c08109e92c0602780471381289e287833f144d2bfe0a2850495fb110421e89c695430abc5504afb88760b5a57cc4ff09e20bac1b84af7888610fc4e34af58132026c04f84f315e708fc1864af189ee10d417582d6954713ec551832495df143c23084e109112bb611f829b06252bae0c285049443143c26c8a2095c72b8c4464ae195c2235a574cae3111d2b9e571889095cb2b8446c4ae39112276c4454ae191a6278446a4a9f859e2a7a55fcabf11412b7e55f88a295bb2afc4524adb93be06aa56cc35b06ed2b5e284839f085e2b56177845095a708e412189c2936b13dc16b82dd136a2a7a568c3a50746052c2824acf81fe13fc19e80f909f12b3627f826d09de0dc2565c1490a092b260bc817513812b1e1ac837694ef29dc24489ab0806271a562c4ff09b6255e1b1837692ab14444aa895703e9288e28784e3144528c627e84fb060228c2561c0b90362031a560c3c50792270a55fc89d13ba227a55ec28b05912aee138834506e12ae60de8ab788d613e255ac50905de0ffc2284ab3891e143a558c45308a226b44d889c6955f13cc02980a300212ab60e9841509112aae21d84b495530f6c4e14a9f8596271a4cbc4f905e60c42540c081005e13ca4d0c2f306212a6e088810f02262a6c4d08a80953b007410b84f29343268428884d308c213ec2368a9c95032a6c089810f02222a0420685089503144427d846d1502134c4cb89c7092e134421e8508932f1444269846109f611b424a82b7132e0c9417b851109a60edc54f4aa788a614224cbc51109f6265c4c98321135e132a4cdc99b12e6270a552c3d513852a8e5408aa1856e271a54fc9c307aa12642674a9d81fa124454084010812271a54dc33b065613fc08784fa9533043c08d8a2e952f11d423784fb0392144254ac2a5051a271a549c297050e271a548c4f701520312547c26d09ea00c40258080951b076c2538510951702d405c89c4951313d41e783cb010a2a1e01c8506950b07dc2884a8383ea1442540c4fb055e0bd41924a7f836a10dc27b4a7d89f20a6c11e830c94f713fc047837094f30dc427f4a778a1e123c2be848c94eb249c49b49d393a621a2539c9d310cd29c64e9886494df274c43149d193a21d2a536c9d10e9129ae4e8874694d327443a24a6793a21d0a532c9d10e81281650286e0940328043664a6394021b2a530ca010d91297e50086c694bb) (ReplayFast.packedGroup 6 0x27e64fe89f8948b0dbc2414a47888e088249dc48108fd292e08f81a893ab072c0a149ff895a12aa4fdc9fb13fd29364fd8672949f293c5264b49969219ba4fbc9f70cdd29364fb867493f327dc4fc4ab9957224725afc8f916bd2fa647b8b5e977b2ef44784bc397862fa25dbcbb717d128565e188ba93a721244e94bdf90922f7a532c84717bd2fae40e88309797207441949e593ca202a4f4c9e910152f465e88bca95c72f445714abf957e2b8a5ebc76d0f01295e3b6878293a31c8c4e84bc18e462f02502ca050e19296e502870a94a3294452d49ff93fe295a5a4cb490cad27de4fb86569487164c52149f18b2627c24efc9df11dd2f165e28bd697d32f1445e4bd9978a22da5bccb7911692f5e5bc88b893ef27dc31f49fb93ee27ea5a4c9f716912ae64898ab896bf23f45af4bbd918a2ef25e1c87717852ede43a8bc293a721744e94bdf90b6274a539c85914e52dee42b8a7294e321545384bdd90a629c2537c85114dd2f264278a6e978f2f1c4094a499492200a5e3ca490ffd27963f589e493d31fa44f249ef8fce27ba4f6c7e513d927ae3f189ea976b2ed44f449e78fbe27a2524ca4913cd2ed652487e097971eec5e54ae38f722f2a5e6c7b717992f3e3da8bce95d31ecc5e74be18f622f825f1c7af17c12b9e5738be297b71eac5f14a4994922f6a573ca490f592f463cb8bd0957f1e545e84bd38f262f4a5bec79117a52f563c78bd497cf1e345f34adf95be2df25f2c78916f929265248be495bf1e2c524ca490ee52b763bb8a4994921d825bbca490ec9274639c89d097831cec4e84a6d8e6e29b25dfc73514d929ae3998a6a94cf1cc45354a698e5e29a2570cae114cd2dfe3958a66949329245bf4ae18e5a2926524871295cb1c5c524ca490df52dd637f8a4994921b9a5ddc6eb1493292436a4a5f94921b62531c6b714c5298635a8a6096e72dcc52f4a5d8d62297a524ca4914b92dce52486b294b71a4452d4a578d1e296a52cc68d14b12ee65dc8a5694ab1a2452b4a49949229525dcc68b1493292433649f9949219c24fdc9fb13f1293e52789f894931954524863c9693292432049fd93fa2d2253ac92314e92d964928a74948715fc52149f18b02290a5afcb5f13e22d925decbbd1771277e4ef8b72977b2ef45dd49df93be2dd25decbbd15c9277e4ef8ae0977b23245de49df918e277a5e1cbc3177d2f165e28bc096f32de45bb4bc397862b725e2cbc515bd2de65bc8abe97872f0c44d4bc5978a22625bccb79112d2f0e5e18ae6978b2f145744b7996f22b8a5e1c87d17852f1643d8bc496f321e45bc49e78fba279a5e5cbcb17692f365e68bc6979f2f3c5e44be197c22f725f1cbe316f52f6e5ed87a917bd2f963c38be493a327445db4a6d94da2f5a535ca6b17b129a65348be894cf299c5f54b7f96fe1ca45324a5d8d5e297252ac68714a927de4fb8a149493292452649f793ee2752524ca49149527de4fb893a949329242fb8a470b7a2912521ca43147e165258ecb1d16e130e61dd850496af2d5c27c4abd804a2af256bcad70a112ac6558850894ef29dc2874bad88622eb256acad50a112c2604c8b0895e300bc5784b5996b213e2579caf309f12cbe597850895db2bb427c4ac7958e13fa55dcabb09fd2b0e56184f69343268427c4a1b8746286a61bca13048d2a3e13a8a8e96db2db42874c3586ee13fa619c10d09f930c608384fc985f041427e4c2d83e61442615c2db09ed30a616c84f6984f11642844c2586ea13fa611c37309fd308606384f6983f051c2824c1d8996144260dc48b0a1d3066249850e982f0c8c27d4c15862213e2609c30f09f1284602d8a10982307c42884c0f81c213e251cca97147128ee54b8a3a939b273401e4c0d818a13da605c1d70a1d302613384f4980f021427a4c05861a13e2601c08709e930064ec816497ff020c27a4bfd802613ca5fdc01109e52fe61c48504970f26ec5c34bf7819e0c0427d4bf58a1e11942018b1697e70e542834bf18746116a546cb1d151a13f25f7c4e108c212d2520c50909ba1144520845497db14241d1840f08a12e1e4d78b86945b0ca455082c6952f2a5c51649fd93fa16fa5bfcb7f0ea12fae5bf875297d32dfc3aa4b7d96fa1e725f3cb7d0f3d2f965be879a97c71ef43e04be18f7a1f0a5efc7bd0f7d2dee5bd87d097bb2dec3e94bdb96f61f3a5bccb7911052dde5bb88aa93bf277c4674b7596ea237a5b9cb7311cd2f665bf875697af2dfc3ac4bd596fa1e825e9cb7d0f452f465be87a4979f1ef43e24bcd8f7a1f1a5e5c7bd0f912f265bd87d4978f2dec3eb4bc596f222125e1cb79110d2f065bb88ac977f2ddc4574bbd93be23425ddcb7511c12ee65b988e8976f2dfc3ad4bb596f61f6255ccab91231280650086de96cb2d944834b5f96be2432502ca050ded2d4e28484ed16a52ece16982cd138d2a5e0e28a970a1d2af600d8027157a13ca5d8c1b7037227125d7ca09007200bc28384f306f60f2c1ca4a8789ee10cc2178a87018d2eb627b8433085e2a1c0624bab89ee00e40d980c497532cc40844ba789ea06440388086974b142421882eb08a12e7e2698b9e95230a6c14984f309ee00bc5484ba3853613ca5d0c2ad0522271a5cfc0fd01e203a427c84fb08da289a5cec4110a112e6e1608979057d2e6607e850e95ab103456a4b978a12))) (q (q (ReplayFast.packedGroup 6 0x335e50480390062272c15484f299ab13d45818945033a2cc265cca9701c6305a604c3cd18112f865f18be10f4e2f946688cb8948713cc521800d13e1333e31c805b0c7529865308cce99a31c44168870e978721cc5e18bd919a1265e4cb84fa99a72b3c07880e9189e13ea613c3b5076e270a651cca3184e13ca668c8c31779298e1e6826d07cd31063ae875f18820bfc27e4c199832143a4e8c2b3056a2cb45504997932e13f25e3c3a50a113306288836309f528561ac835b09f6070c2884cc589fe0d1c53c4cc39986331450a4a65998633145324bc5998a2f1263ecc7d19822f1a52dca5b13a12f0652d8bc093fb33044fe4a4f9982293a5a4ccc1169127ee4fd8a62949b33045264bb7998a2eda524cc7d198229225e1ccc51785297663e8a5c977b330c5de49df9986277a5ecccc517b12de66628b78999f31f436d4ccb98fa1b72500ca010de92e160ca8b85199533362308c04999706640cb84b4999310c42198c0c998f118c0de850e96e714242068a1895332ca4288836306b613ec54c84fc97f314141bd8bf8934f2b544d38b7294a30e842844a078062067c58149a5941208ac4d28b02940b025404e89c495bf325c56f4bf781a22fdc27e4a5b9402296c37c8a050dc6152437249fb998227ec3428683140e294264bc84b192e2132662c893198a14145bb8894998b224c1dd889499871424476843311d528065008c7d8da231f43694cc18b763304282821d0b7133062dd80270b7128163798a0494a329345284c938dca0af43714c27984e324c2824c7b941231ea65fcbad18a631141614cbd8ff604d43fe4cb7858e0b0462a8c7d196d2ea65d484fc996f13cc0188cb69977250c4e04cb9976a2dfa584c43109ee10bc283803918a60ccc1608b09196f0864282821309e6015c10d8213196b13cc659c12d17f532c613883e698bf10c427b8099175926d621c89b5051e317a657c29509e526960cf850693eb2ca44fa49a3934626925fcc21517f1288619a8a20964b067c5924cad8a1e0cd42388c1a99570bf46094c4989fe03f46244ca989ee06c405c8b8a96b72d6c6484c8199020b1a542cbb11509329e1498c82994b203c2aa880c99471fec09c87fc991f323c27c4ca1867e301264fc40d17312b0e6108ac3016a271264ec29b1701326e45888b3034a068c4e04c998c72017431d4b5596aa14224e6c0231399325e41b85571069325605b802d171531a6283822b18d1324e3fd837f0ff9324660f8553159528ce27c8b671465323e1948a2d16c60bd4646c3ff080e271a50fc6e5143e1b8a645c80f027a2032603cc6f1662301a544ca891582276c5984c8985ea271a643ca09079e31ea642caa109f5320e1948a2d154232062b682c897030ca45c04a11849a284263fcb31180531f6622829909ed31ee1328b0298f30b142b782be980725142948c0298ef0b2415f8407154131d61648571058531ce1e783cb079a31c6592850698df063c0cd89c098af128424b8c5698db0a7414489c698d7109c21589c7051228b24e6c1571399291e10f8a4704952e8e54e801b17460afa4fcc639049a18ea551c4fb09f20cac5518c4f13f131a6283839d18b9319e2368335162d28564f3882b108a2dec573882710822852632c2a309e5318e1fe8471162d306658a857518312a4e54982c698c3143c19a8b17058e11c45494c5f885210e44e34a39882614124fac9f50a21277612989dd138129161b68a45147131265678c4898bb0dec5f94c5b91ea2ec44794c59847e13ca62bc511022213f2624cc4901d213fa540c23b15013156163856705812abe279801b025a00d45574c53884e10ac5504c278ff604bc3fe4c518e2202ec3874c4b825a00d45fd4c498a1e312462583b509f63144243847109f613fc2848b1b01e2309a628c50f162e10342844c2789f2313c4e3842b053a12d45c78ac0963714242138b1b096a26dc1ef8c26989f13e417a8289182931361ef84b4989713fc23080f109f1312628784ff0a12103458a846101e213e259dcb3b09ed311e27a8b311805311614f80a509f126964d28b14980304ac6004c2d8a222ca46164c438e222ecc3874c418eba2d9c3af4b71906e20d45b8838d0a2930fe47a8af711e530f637280ad0dc5297e04c809f0136301411e84f296b704ec5ad4aa587b22a92507cc2b141e297a61dc66b00e619a25b8c837072620d25dccbb9168d2b865048ae095f708ac57d49ab962a26ac5594a3f887612fa4fbc3fd138d2ee62bc8aa695b704dc56d49f988e2271a5b9cab1162d297e16789c696eb04c44e04bbb906e0e3c41a4a6590362064532882d1052210c41f8b7b142b2f744398871142a2f644618bbc95cb14241fe8b47135a306a570c2d518192dde0c183bf0a1d2b76411883c95bf208c41c4ae790022042524ca49102d279e400881697b72f6c4f34be58eea2f925bfcb7f0ec52ed637e871494bb1b5c3744a5594aa29725e3cbc7149329245da8ae715be2b745bb8ae115ca2eec5ba4b5796ae13d25ddcbbb14be2dcc4fc8bb893fb27f44fb4a4f93fa293a4fdc9fd13f529364fe8a4c978f27f45e34a4993fa29225dac9fd17692b9e4fe8ae695bf27f456f4add93fa2b725bbc9fd16ed2b864fe8ae095cb27f45724b7593fa2dd25ddc9fd1775297e4fe8a5e96e727f45b94bb993fa2ee25a4c9fd1691) (ReplayFast.packedGroup 6 0x353428449d9993627645544d41885e35024f2c81917822afc5008bbf1a661df45be8bcd13ca206c5e588fb0a122f0c4c08be917b630fc5f28c9317ee2dfa4bfc509081625fa689c50f09c62c8c6898431079e31ec4bd8c29137e29da634c507087631a26b0c8351785357e4ae8c909abb13fc19d8a789ab72eec5e14d5989fe0cec5174d578c72277631d805f13b9355607684fa997732ec5d449ff964a141a50dc4f3186e286c1248b3713fe131c51e4c4b942631142b58c4a960b2c142874ce7879e0f2c5818ce70a0d354e1d18c03128a141c2178bae983b2a94593c511164e307424c8477138528fe1e58a3e9aa305dc0bd8b3093bb18e431d89f9199e277252dc4fd0232296a5eecbdd1979353e52a8a5c944b320415b80ef09f535166a2850f0a12137c1de840d14492c1e2838031032a2c1a67bccf709f9353620583a31749351607e8d4494c3273c1778b6a99f733ec5304d479a8e13fa6a5c4ff09e22ada6a4cb2509ed351e1388af89a1f343c27f4ad989fe135456c4d4589fe09c42748ab70a11296e27e8a5b1751350e06f8c1494b7034c4e04ce393ce20ac5b7884513a6338a5e4cbc91a7132964f68d309a1f09c46874a0b8cd6282c3344d1b9a36279c652882b14b535061e58a9e9a7f29a469e4bd793d634ea661c06b12892f860178c0c94c32e745c8498193ce20ac5b7883f130220ec65e8bc917b234e44618b791182277e47d89de99d3143c2068cd696df2dbc6744b7596ea2982620cc4117c1346e5b78d1b198531f66208b7516de31f252acb7514a927965b789e495cf2dbc5734bb79a362eda524cc4116ea29224f3cb6f13cd27a65b789e896ff31045bf4bc1978231045eb4a5798822f0452b4d3d98821d9a69dcb6f100934e668d886e9403280438f49fb93f61bc269bca010e4134d662087689a6731043b54d3196de201a697cb6f101132f668d8870968b346c4394ca393f61bba61ec829102a296e4228a5a9a4705cc6914ccb837e06b46054d1983f61442693c99d1a4d29964db8aa093270fa44c9899d138534a627c8461065634a25e1cd1b10362064417884316f6274c5e18a6510e2329468c4cf199e20ee42874b0587722c12668cb3118de2ffa52dc82519c7346c6714b8b89ee00e45c54bcf84da13c41bc4c4398a2310c27b4a4f93f62dd46208b6f1a361bbc381871b14ce1da43bd8bd5149e296453086ed0e021c6453487670ef22f9c5e789ed100e13f43d38c3b17c627f44f58a55100a297440c8bb510522dfc4228be513a62f6c4f3882519c721046714bf794ba2ed2648cc910a092f065008bc117ee13f452d8cd10e4d2fde5008bc114b631443924a0193f628043778bf709f6332c61e86f897ef27ec5008b510ddd31066208bf709f12dbe5b7850519462d142834bc18e3e2f024fdc9fb16eb1ab467c86aa927f008449f8b7517f52d165a28cbd09e5312e62584f29a5b10342844997959e13e42a68a9b132d34ae1798c1299eb143c1dc8cf49a530bdc6094d279332270a529c4f90512294a554c8b1155222ca692c1951605348e0e08c0a9a43299c535872518a21c6265fcc53197e273c1604d1f936e12da68ec9b7138d2cb65968b34974b14242738ba492ff14241cf842f17212a165428510930f261c4bf8c2a92f7272c4bd8c289a3721b45e3886a99f706bc67d8508944328842874cfb87461412540c4f514262a02600c17903363002622cc4519f613da4d9c4b5136612e268cc81517ba20ac41f4d1789ea012c5814aeb87762baa54fc4e90969335e2878cf3077a2c5266cc40d162d25964b2895919b128e61498a3895570f3c0ca81971556141a4dac031007213cc50489b519ae2a7c6144d15811a29ea54cc121139e2a645174c59941200e401a84f518b23022666c34709f20a6c6664afb89ee0a5457d4d13886212ea688ccc71809343e2748a789a1b273c0658a78994b2084652881e9a172c7425b4d05807234146734d0987c612da683c509074613945c84ceb88c203dc2874b4389ea2d0c637819b009233aa682c2eb09ed340e67e8cfe967708545ca49cf939e2cea680ca2d09f5269611389a494a329445cb4cff8a120e8456a4b5f88162e4251cc01b14722d7a67ec4330a112d7e00c8a9d057d269e1a389a693bf277c5af4a0194021c22665ca010e0d27ee4fd8cca993318e431d8c99142213ea67dc2ab09e602ac15384f899f3023c27a826f012213fa4dac9b509ed301e60384f495872b0c27b49a5934a13d2572cae50a1d283e50784f698cb01346324a3181ea13e2503ca0709e92e8e0128ba2992b325427b4afb95f613da543c431150d300e60184f4946728cc5184ae1988a2b825dccbb90a1133de5b38b5c99eb2c54679c4eb0a1133a6412882719d2208255bcab709fd2aa61eb8aa8956f0bbc19b8a7896df328c5b7850695130f3454484f4998f331c55b4cf18a1e104c1a38b1499df13fc138834914f133b61978378965314445948a8298d3141c1e58c6897ef1d745fb875e99d731fc27a4c6589f2284c0258c65180933a640f8ca515cd339e50480391395282e0378a0a99cb13145594ce394e62f0c438898197ba29c464b883a92f325e44c08c2a99c3272c2a582de99bf2c745ae4b3f967e13d266ec4f3014200c400f812d00ae2fea66dc50907462e4266cc9411381302627a826d1811)) (q (ReplayFast.packedGroup 6 0x34ec5718be918b63044279802f15ad30461028c1095af13cc0538ad717f52b8e3d38a01177e34cc3be8b7d179a27bc697881b105a295c57189e917d6194c4fc8a4e98b314446b7850f03fe14240fe8d4b04b6359c27f82ef066e34546b181f91622284c213842f0a0e31640778c03160613ec0368d5118a631bc5618505020229945ce8c8d157a357a561c5111ade143c28481f9085e141c0ff81fd1a96096c6b384ff05de0cdc6b185651622316407784fb145e24fc080840f18a610bc283842b084e33f46358a2d18aa278462284f3158607440e68ada927f284c28482ef066e34546398b2b0a1e10c41498b2317da12dc66389910616119c1828505163a0d540c08101190a2e741ff80ef09f625b428383a1165e26dc63b8c8d15422a744eb8069133624fc1158c11840e2fca49fca9d0a120bbc2188bed0a2213cc0178cc3128a01c4036893f197625944ae8c1115962b5c5d8493f89e61414288894b026224fc57f8acb017e029c4a48b5d1762292c519499b933a266c51e8c17095e266449d496d8a0a284c6008c031662276c6af8a9d00362e04279849f0476270a642cb4717460b1c4db8d6519092c462878b1101ee13e2588c50f09fe142417784f708622fb4282818110421c945b28b611222246c55c88bf11f61f6c61d8a4d0a22194c50983371a960a4c5888a2f1a2a096c13582731ada30ac6738a09165604043428cc713220c2c233830506a626244b684b716061be452c876f0f4e2c744df8b751782287c4fd86ed0e061c0469b871d1a422efc69a8d330efe1dec5718bd313d22f344f78d2f17d63244283884b074228645978afb14362ad45ce8c8d170e13cc1ee8c4313ae261c55e82c911661c6407789f100d229a427d8785169234f45ea8a550ef22ba452e8be713da2ed46208d3116fe27ac40d8be51a7620b45ed881917be346c4148be9108a2e344798c5b168a06dc0dc81bb088a2b5c4f2851515962ff441a89c912d6257449e8961146e28d44ea814e992314140808293030230046488b3101de13ec5168c77173a2a746afcd5f00d1286e4df8b1d0a1e142417784f708622fb42828181074228645978afb07d62ad45ce8c8d170e267455e899b147a286c0778c17095e263c49dc93b1475324628281010526060407784fb145a31dc5ce83ff153a2ecc0348c91185e25744a18c6e9adf14446b38d6f09fe07ec6244d25807234924baca8b12ea2712661c08b198525d60ee8b5c97c313dc0518be092e725cc4ba8c1693f318e431d89f9049e2dc26b0c84b12c235824eec6390c7627e466789dd04a627644e18c010a0e212c6ad49d193a22ce26b7cd671ac635bc5728d6b163635c46264a65885e314c65a8506989b0ee4282850905de10341a38a131a82141c07a8cb501ca13ec6298c4d15a935c649c84fb08ba0ee4282850905de10341a38a131ae203d456a8b5319fe0f7c28384b714ca32d258dc3b90a0a2bac28482ef081a0d1c509830b06122e8c68a8b1b1aca03d427d8a2d058e049407b8bf5063e35626b5c509081a359c1a38d6b03aa2c526b5cd671ac635bc6b5893909f62b9422e850905de0d1c6b880f50a120bbc5f6850519fe141c5a98ad5081a0d1c50981d5196a306c18f8aa106f226dc6844d719a2a331c49c84fb081a284c0788c53159a03d41638c4517ee303a65ac2c718aa0b0462284f3153a32d2572c509081a14440fc8d67068e2b9458a83b5162e35c40fd82ef1ac635bc5098d15145e29e456680f5165625dc1f289b515aa2a9c67e89ad13622634522831f058e31546308c4509e613dc59e802f03ca25146108103181d2b9628881fb1ace2b9428482ef068e29e41f284b315a92b464ae8ad0996b00c465a4ae58a2207ec0fc850905de359c1a38a131a2a2b340f384b308ba2c0c5728b5319fe28242838b25140535c628881fb03f21424177840d1ade0d1c6b38a1306160c246b58d15145e2c1458b8aeb01ea14141638ba3063e260e6b284fa989f313c14484fb182a260c6b24d6f9ade13e46b38a1308c204940ea83470a12103458b84f905de0ee42828ba315d6352c68a8a2f07ca359427d8c4f0636269c60a4d6f9ad613e24c1c983157935b667384b49ad70d1c284840d03aa2bba6b4cd6502ea05e452d4a45948a0daa6b3c4e50a11358e6b18508971b2dec5398c97107d2b061da8c271582128c25c497b974635925b8c25100b62dc44ec8bc29a4f091411d8d269967006c6594d6389fa358c4da8c4909fa25ec6b18511159e0bbc5c6850f03fe28bc1ac80ef09f52e361778d151426049420682ef15d6331451783e506b22b5455384fb136210ac6b28a9d17362e3416049b58a2207e40fd850f09fe0bbc1a38a7b145e0d6427d83b90a0a0bbc1a3840d136a039427c49b595d6284c5d18d658a7601a26b1c4fd0a22284c6b181f903f6143c27f840d068e0bbc58a8a7b1aca13dc5b98acd0a0e067c2598b0315ca26d26b2c5111ac607ec27f82ef03f2143c2068347162a29ec5098acd164a141c2598cfe9ac7312427e851105de358c0ff8acf158e03bc27d4d63824a143c2068347144613e427e82ef145e0d6407284fa9497304406d8a4b034d25ee27e810101f6143c27f82ef068e28bc1ac80ed09f531ee24d84be99630f2c1d08cb097ef10bc54385070206300a649c1df1751260652c8b749a9b) (ReplayFast.packedGroup 6 0x269c2874d539aa613d25fbcbf709e92e6e2b88b9a92eb25d427e4ac18af62b02681c4ef1a05325e64b8508927324e427f4cb189da32c2661ccc309e9349669284f49997332c2874a8184722a02679ccf314a133fe2778cfe9803013c6004b25964a13d2562c4f9158a03dc2874ac599a2293c27c8ca1158a03dc6784ac5949e328428484f9158a01345998a6918e6334451882ef13fe13ec196893909fa2d4c2838039159a2d0c4a6894b081a14145ba8aaf14ca05d461184bd15aa31e41f28a9d155a25740344a69949e27fc27d832d0a120bbc6688d1496eb293c4ff84fb0a120bbc196840d19a22d4c28384f9009a32842828cb5063e03dc58b4b5389f22d4c07b850e94b31e9c27e8c3b149a29645ba86ed0e021c645348d3d0ef22f9c5f189eb1a76328c3818d370e3629b4699877d16fa2f344f78d2f14ce34d43bd8bd515d227b4698881b105a2f0455f89e917d62f0a5a9ccd1149e14242178cfe93ff039427c4c97880610b45c8493986b228ba61ec5051042322c61e4ac599a214245278a3105de2aea518c125149f13fc07884f899d3143c1a58ce89943328428780f709f12aa65548a4e99f72e7467d8b929943328451882ef0a1128c66508a31068e33440928a2e93a3141c4e88c54946332841a384f91666331c5188ac5127214242068125159a013464b8c7313fe11741ac84fd19a22d4c1638c55188a303c5fb8cff17da141c557850496a714246298aa11a3e2d4a64bcca119a20d1c68a49ff868e2ccc66881fb09662b3468a8cff13fd24e649c84fa958b14242888ca1068e0bbc49c84fb024a2b12650c4f901e213fa658c3bd19612dee5bd8b44976727bc6974b5f8a120e8c5af4a0f89ee30ac5078bb293a72c7c2794b339666274c2a8850e93a7274c59984f71ace03c427c82931941274e59980f109f2118459985510a1d2cce27b8cd109fe0b9c5994bdf97be274c64b88429473309c5594bb397662d72599cb3301ee28e264cc509074610145c8495792ae13fa51ccb33147213e45dd80ef09f52cce5678b330a1e28e456280e509f52cce28784ff09ee359c5994af989fe09c419c8af892af0cb44ab4bbb89fe0c9c4ab4bc3949e2f0c5dd8c98947328e407b8a2a984b15cc6124a2b89ee13fc6b38a2b09f2144451c81f909ee359c2338b9505462b3c27b8509086230ac53c81010a1203bc27d8c8f137626fc6848b54972b13cc56784f908ce13dc28484ff1a8e29e453d8101009609b427c84f70a1210c45f682930a0a30ac6738181003612dc6b289bf191e13ea51cc4ff0a1e0d1c51c8b950a12359c27b850f185210c453d8a7909fe26940268d12972b2e542844989973a357a5cac4f70862143c22e8d67147213fc6148a7919d628bc4bb8273146213dc14a840d1856272c5ca8c55131208941088b870a2a0e6c22d4c2989f20a8c2308c04934b13dc53d804d134a0a544e54d6395d6260a51ccacf0a1213fc27b8a79145e143c53d84f31472015c2188d63185210c42878d4d16e61412689c4f71a262c8a5b9c93909f613cc02b850f16e62b54206850707ca306c66e831f196930a628784f719d62fbc689c3e11a25358e02b84f714f62b345038b730a0d28e627f850f09ee13e46ac8b2b067629ec53c84f30a2233bc0258a390a1213e46b384f70a1e11846098c0508622c146b18505185213f45b38b0d00e235a427d8d2906362acc58b83e1184e0ff425f849f152930a61a6834f1852321c25f4d679ace35246a280f109f1359e2848d4909fe359c1778aba9a93352428785511add338e0c08d511aa614126b7cd6f1a92143c07b84f897a328045df8d330efa2f045be8bd113d2328c61d8a4d0d0a29645ba86ed0e0a1c6c5338d350ef62f5457489ed1a62206c5e587010e3229a469e877917ce2f8c4f58d3b103220bc6718bdb17ca2dfc5da8a5d14aa27f431c863b199e017c59889c117fe063c6b04d6f89fe0cdc6b78cd1144e13ec1b18a2f05de1422513cd4901de143a6b1cb1d03c612ea4bdc4ff05ce28ba5dcc5071772300a6a4cd4909f203c427f897b05de14224bdc4ff068e35bc6a48ac5127213ea6a4cd4919a225ec0928c4892f70cfc6b784ff12f613ec56282ef0a1125ee668897b19f22adc284497b8a1213fc230833f19a2284c20681d505de25ea6a4cd491ac603c427c4d639ade33446a48509081a08046b184fb08da289a6b1c0e91a9125ee6788b150a0a2bac4bd4d4983aa35225dccc01166135266b78d49127233445dc825b156e14226a4c4ff09f60d1c56282ef0a112ee66688bb919f22adc2844bb99ade334450984ff08c20d1c28482ef081a28bc58b84c917722d1c28384311a913346272850892bb2f1c1d08c1f0a0e257401c8cd09737101c6468aa1157931e65a38c5518f22e6c4db89af0542271a6b7cd6f0a1e358c07b84f89ac714446b38d631ade143c0ff81fd03f215945888c5116ca2d84488891b157213fc28482ef117e23ec3ed8c3b149a284c19b8d4b145e345412d827318e61a1452c8b7513f624fc3938c5917da2a7c25b85051042331c4c883070616119c1828b1d06aa0604080876f0f4e1be46428703173a0ffc38d8a6701de34d427d87850ef62d441af896d17aa1bb4283884b15d21c041d089ed0e322cdc6988a69136e34f45c08c8d15421de454e89d713362f9c4598be313d6)))) (q (q (q (ReplayFast.packedGroup 6 0x268e4d184fb1526143c2308add067613dc63984b5097e07a460c85070742325c5248a09005e2d045f984f3133e0e0451c8b58950f33bc2878a930676290c538850508c233f45438a7d09e62c1c2178508950f143c2708a710a0a33bc27b8a8702fa2a042844a878a1e2a4c2308509170a142407d8a8699df143c549846119de33a42844cef9526143c2308a4309c233bc6068a710a0a13dc2848d2d8a1e2a4c19d840d05de2c5c58a8ba316ee359427d8cb519fe141a65aca931746312c18e8cb499df143c549846119de33a42844cef8a1e2a4c19d8cef16ee34b45114cef8a1e29c42828c0d0a122a06549833b081a0bbc4c1ca651746260a625cc1318963052606cc0d0a1128e628782f718fa28e2606ca430a1e13845388505152611846068add09ee31cc25a84bf150213f40f4833b01f630646778507129e2ddc0ba83a114c6311a677ca930a1e118427b8c73097e12d419d8cef134613ec60c85070742274c64b8a49141200bc5a08bf309e6267c5ac82f7184d325e19d8461139e325c59b8acd172226a44db8c8916ad274e549850f08c231cc25f833b14c62c0c5ab8b4105ea26f453b4c1989ee00e45928c1914912a060f4850f15260cec270846109ee12842518a81184e274c2844a81950232aa4e9c50f15260cec2308a7705f6304c60a8b570ad6274c5314cef8a1e33bc1388cd7077a113c1f349a3804a3592606c50f09ee30342848c7195260cec2308a87019631c2606c50f15260cec2708c0d16ee268c23089ab1566288c4a784f718e633f4538850503d626cc25c89c7163a2e8427e8509085e112450b850707d6298c0658a9b1716130c601895502062ea250bca93067610bc2258507159a063c601806d15912e86549850f1486138423084f718e607ac4d98cfd06760bec60a8ba109e600bc50b8d54981b03ec6064c71885e31c45d64c0d89ee143c6068953150e1422524c4f714922c0a4a9c4f718e6143c549833b09c229c4230895303d612e458e850914bf2a4c27b842f0a0e063c5c78a5f04e234345d64b8f89ee10bc283803909fa33f42828025171e2eb45c58c951952273457a80af016628146618b5a971f14140128069153202c46af8cba981b143c27b8509150e07ac6064a8795260cec2308a87085e31c657a8c70981b13dc6aa80390a0e10bc2844d558a1e290c270850919fa143c549833b08c235544e7844b181a2c546228b8f158135566578d5494e32a4c28784610686104c67a4b6596d62a444cb4add879e07ac25a4a4995ea303263ec47305ee270a521c0df15252a1e54984ff06762eb454389cf017a2b345814a0b881a2e8a62ec507045631724abc4d512ad2e4e2078b9299a30cb449c4bf9873e2fe256ac50909da2b525b0cb6119a127065758b14950b2a145a7494d904220a44a689c11416290c63e8a49104e210456e4cd199a22d9256ecadd14e12a4e54984e50a112a4e27c8a9301ee143a4a6c94d193630f2594c95912be2ca2549c4f9152603c427f4a9389f22a4c28482ef01e23312549c4f9152603c427f4a93952613cc27c804d19f21424612826d140e141c2178cfe952713e454980f109fd2a4e13684f9009a33e42848c251526141c2178cfe9527067c5928a93160613dc14a8d0495272c9421884f69833273c5664caf866224e2612cc250a1e31241a38caf09f2306428482ef1272039427d4c1981e213e2612c4f9184a039c27d4c25984a30641778508983313e407984fe984b32bc27c8c25065a0d640798a2e984b13e407984fe995f32bc07a84f8995f13e465780e509f532be567850909f232bc17780f114f213e4026850901ee143c2068acf195e0bbc61283b90a0a29941f28b90984b142427c80f1195e0bbc612850909f203dc287840d1832331c5678caf05de03c4566804d09fa2a4c62982c7188a2fdc6074a9389fa13e45498b4b01ee143c5678509195e0bbc0788acd009a300c03687db0f4e03943c287710df22d446518c3b149a1a144c086ed0e021c7469b877d16fa2f345d98c39195a310c38c8a6b0ef62f545748ca51036246c4878a4f14ea10345108b611572306c60c845f0a22194c4bd84f70e4e00e46928d3f16062d0c45f877903362f9c6ab8c9b17c627f45e88bd71a9e20645da882f16fe2f945ed89e716de20ac420884514e633fc4268bdd17b2230c4ef88c116f22f245f685051042322c5738adc92f71034177897b167e347c5628bf10a092a4e28484f901ee143c6578507085e33fa68fcd1f15252d2e2848caf05de2b3c27c827116962c245db850f077a306c67f8507196e0c7c6764bb781ee13e25a5ccaf0a120bbc56784f91696343a691cd230a1d32be27c80f109fd2cb628383a11659274628383a113a133966728a2e984b13fc67c8c251a292cfe25883cb0a0e0f341e78b3f195e339a549caa1152532b62878401195929c65388bb711862f145e48adf14dd30e6287840908ba30625bbcb7718712a3e1e783cb151e141a562c485063e32d2659ccb309e5293e27c80f50a12293c56282ef13fe13ec5188ca119a20cb461a83630a2207e42878cf116e92b1627c80f515892ede5db8bbc94df29bc69c4d379a6e29b2500ca01177d328e651870294e729cc5a24a7194e232f2536ca6d1a652efe5df8d3294d729ac69a4a6794ce34d26b6cd6d09e9339e1e68ce6934f) (ReplayFast.packedGroup 6 0x31541578317182a2bb46638467173607046918959169e2bdc6164b9b9526119c66384fd137a28b6549829b145a2e6c4e88c0318022cc25fecd5f19d22a045498427085629942268a13009a012c08084f30536323c07784fa9abf33a454081811486139c5498d5f066e0bbc5fe8a13009a012c02784f305362d8c6888b91173a327c6058b6d145e13ec5958a1506c60be427e85111a46324e6498b0097fb13dc6748a431502357c08082ef15260cdc0c084e718fe2e74207840715e6331c6058c9f16da03dc55b8a2f09f62cac50a836309fa14446658d23137a3274279801b00d22ff4531825b04ba28745298bf3166a323409a89b916162bfa5fec4f3003600bc27e8a93160633544a284b712c62cc4098819317fa2fec1f58947014e26744e289751422278c5b38aa1197126f663984f6993b2a4c19b8b9d16da13ec14d8b9b05de139c64f8a2f06c61444691835f06c22adc64e826d13792e6e15a821118e93276549829b173a2db427d8407081e0bbc64e8c8f173630424dec27318062cc44de8c01165a2c0a4decb3100fa33540cd89bd096d300e6018945165b28245964af385de2a4c19b818109ce2bcc279802f01ee313c64689b7079e0f3458149b7897e26dc59b4af382020bbc549833709ce0a6c07784fb01ee03f45798c05182a28bc18b8c7518e612d45928c1098ff357c17784e71721357e6748a93084e10ac08082ef14ca284c026804b09e60a6c64780ef09f5299667481811526290c2178507020229941778337084e260c6468b9b198e03dc6274b9b973a0bbc549833709ce2db46008b9909f62adc6688b9b04da13f46af8c7e9307260c5494a6585de2a4c19b8bf9081e13cc5d1804b1aca299427d4a8199d22a4c2828a81009613cc0808bf9866e0a6c10a8b92950314142738a9319d213dc5408337081e0bbc5fc80ef01fa13ec66884fd19b6314e2078a9319fa10bc213842b18a632fc63585071906315454e89e1188a2e0c2798bfb026e2a2a5fcc505081e00e4017850717f213ca540c10119d125fe27383a314c5290e5218a13009a012c66684f294872a4c19d846109ce33a427b840d14862bac4bf810115020bbc5d18d6500d203f40e784fb1ab229fc668836316560f3c25a84bf151a06440ce8b2892ff103452183b90a09290e5218a93067611842738ce909ee12544bf818102020bbc07b8ba31aca03f427d8d59196a0c7c28382c71a062a424bfc2ef19d2290c282897f175a139c5af4bad89ee2eb421784270856141c177803915260cec2308c45180a139c24a8a5b079e2e141d1819f07d612e469384f30136320c5b4497f85de290c27384f712fe141c01c8cdb15260cec67e8cc918be2f846228b3b09e5290e67484f714862bac1dc850502022a0459c81cf14fd290e4e78a93067611842738ce914862a646028c1312fa2ac42828181081a12545d18d6509f603f418d8d5895632a4c19d84e7139e1184205849508162ac42158c9895630e8c5584a9981ee33a2521cce909ee290c4e78a93067611842738a990a0a06040808a8115aa103424a8ba31aca13ec65a83a10a0d2a664e784e708162a64683842b19b5341e54984e7139e0cec230840b092a0e8c1448ab09533139c4e7897f0a0e00e4549833b08c2102c24a8a99182a296c683842b154d296e54984e71606096c07e8d5c954f2a5c54983cf170a0e8c0cd818f033e12e41f58aa715622c7426082f505f62a0c28884fb034a296a521c0f719d3143c6748a930686290c509846119fe012c279829b180933a62878a930676290c5098461009a012c602829b09e5290e549850f08c2290c67485089487142452184f719fe358c67a85050a1e2a4c27f834308c2137c2068b17162a2bac5438b6b16ca34ac07489f5132e15ac6248c4506060a742798bab03da2a8c01785071a2e315c5c44a87950e10345498343139e2e8c6b284fb081a273c549834308c232d4679850699eb143c549834308c2104c67a4d638a1e2a4c1a184610a12137c2068d63162a0ee42824cff81e213fa543c0fb09fd290e549850f08c2290c674850894e312d453884be9487143c52184f7150e33fc53fc4e31526118463984b5097e2a3428481ef081a0bbc53f4cff950e143c2718a9308c20f3c25a819f19fe141a59cc4e3152611841e784b5033e33fc28349bd937a2ce2594cb2919752a1e5438cf11382142252fcb250a0d312e59480689383143c2718a9306761184540840d138133c667884f70a1e31c42844cf181ea33c45438a430a120f3c012850f09c62a4c19d846109ee10bc21385071802067c62584b901da2c7427d82f305ea297c5758a7699e3143c2718a9308c233c2543c5051526143c23084e319e129c654681ee9487143c27b8a4309c229c42828a8715ba1422695c4ff08c22dac54d854d09fa34ac27d4add95ba143c549846119d12b762878d6315260d0c2308add189207a45b28b970a120e8458f850709e62bcc5924d638a1e13fc07d8a930686118467e8b65139e14242068b1514ca2e8c6b14b6589fe2a4c2308b64950f143c5498461150e33a42844a879526143c2308a4309c22a1c538850509ee33bc696850899df14242878a4309c229c42828cef02fa03ec54389a2968300bc2798a090a0e143c549833b08c212fc5a08bf3133e26f41c1838116b231f417a89f71451)) (q (ReplayFast.packedGroup 6 0x32c45058ac91aca01a407884fb12ca257c60a82f514822a0a5ddc4bf163a2eec5494af995262a94287833b08c23192657ca93069a0d4418a8263097d356650480c3139529ee5498aa50a1e0cec23082eb09ce29ec6ac8caf09f62c1457c8505141631946b28b77081a288a6acc4e705d62a942878a931ab22cac19d8a7b1aba118421884fd19be2c1457c850518ca339c6b684bf163a2d9c6728a0b12aa33545ddca0913962eec563495592aa312a5ddc07d018230c2696ca930a1e0cec582850501da03946964ac7897e2c7458180c1018633dc5ae8a7101ba3052672c50f1ab2357467284c707ca103422d4b6795262ccc6b381e7062a2c0c0608cf699bf13f4549825b19be2d9c18a4cdf84ba097c6708cdf097d2a96549829305d6139c54980ef09f60c9c5528ac717752a9654980ef09f60c9c5528aeb1ace2ccc273812703fe0804639851116460d8c233846919d62d8c17a82f715f92eee54980ef09f60c9c5528aeb1ace2ccc21882eb09ce29e453d8a2f177609b46398b2b0a22342c0fc84b71646119c2348ceb16c62a2467b82f501822c0c0cd850714322cbc4d48d1c954b2bac6b38a93009a2a944f980ef09f527ce19389f2954b2a9407784fa9a17078c6854aa5809a013c29a8aeb1ace139c549832718ca2d8c233846905ea0bdc54481ff154a144257ecafd18392a2627e8aeb16662a4c6b3832716c60bdc54482f908620bac2738bbb145e144459581f9096e2c745d489db1386127c0808c8e95d72b3c17584e71a2a2bac21882eb09ce2a4c08082931a8a319407e80ef01ee29e451784fb182a09b459589a117760be418b84fd0a220b1c6408d6d03b20ffc2038505141e297c5794d459a8a2a4a4bbc3cf033e2c8a575c0fd15d60bac2738ac701de13ea575c2eb09ce345407e8aeb152611842338cc708620bac2738a79145e25dc6a3810104da09cc149896f172614145b68b9d19f60b1c5a78ba51432262c4b489af170e0e6c1f1850705be145411284f30096281c0778d1f09f525be54984e705d62bac6a3810114f228bc4b784fd08ce28942828af109e62ee407784fa97732a4c1498977165633ac1b1835f0a222ee45098b0116c601c40ef8b0e97732a4c149827304da33ac2308467198e10c41758ce717723272578c50515260a4c139826d12ee2cac67584fd08c211a42338cc708620bac2738af10096006c5478bb919aa01a46b28b03128a12dc27d8b31163a0d8c1af89510a22332c5168bfb138a025c0538a97150a302a516ca9308c2119c663843105d6327664e8a2c938b13ec282801b05262fec05f8097014e33dc4e28b6313c62a8463b8973182e30dc1288a46944b2a4c149826d08620bac27383a317f228942078baf09e62fc4077804b151e13ec66a8d1e97272a4c14982eb07462e4c5fc840f153a13cc22d80ef009613ec0348ca706c6257c4ac843f18592db65b68d2319812bae4b782eb09ce345427e843102fe05ec0c08aeb02ee3544282897f1aa60e8c023804b175e301c634496f95260a4c07e896e98d331a4279496f85d62a4c21889cb141230ac230846908ce331c2738a7b14f228bc675825d12de2c846a38101148614146468979130a31d41638abd16c608145ce8b6d18162a5c4b34c8d89ce0bac2188a9308ce290c2828b2b09fa11846638c8d01de26fc4dd82d309f60d8c2888d011426013c5b18b67062e30cc1638b31173a348a680cce7160612dc0cf8b2f0a0d290e640840f1485323623380ef191a3402590c4e705d629ec27e8431030214140bd81771aa2251459083a3008e012c1e78c0718ba13ca521cb8717e1259e4b98c17186e259c5234d5f9526357c5218b9d19d22a042738c7f01fa0f9455b4a4385de2a4c19b8a8115d6290c2738ce9164e284c026804b009e13cc14d8d1116c62db45cc8c0b09f633444ab8a2f05f213f42888b2b19252c9e5408a43164e2a4c2738b9907ca2ada593cb2709ee33a45218a8115d6357c54982ef14ca03bc27d8b510f0a1be4488865309ce31fc5798387198e327c60580f70fb62adc66889570ede13f42888b61038226f464e84f3003601a413684f3003613dc01784fd18a2208439386851606251466a894112c62cc448d8c6f169a04c455c8507109622fc5fd83dd012e029c4598c5b14b223ec5f44b27820233a26afca9319d214141d18d5f009613cc0808bf8954b2a941b18afd164d344619b829b1a21324e0e08c929abf1414207850509ce0bbc5c882ef15260cdc2738ce909ee357c5e380ef09f52f1e21785070072314c27e80fd1271357e0808ce89503290c2738a9319d22a040c08d5f178e2ff4509804d0096013c279810117f20cdc177829b16c6344462a8c9f173a03bc0338a2f183e302c27d8b2b06b20d8c4ad82f909fa324c2884c5585362d8c62a80ef09f60c5c07e8a2e97fb2ff46af8ce91502290c27b897101de13ec5688cc71a952b465ce82ef1526139c64f8ab719a22eec27e85111a462ee61d0826d1771352e5498a5f193e352a4b8cce915020bbc54983371abe060427384f71746359403480fd09f62adc66884fd12e213cc017826d1606251403683a10a0e04b45688c6e94bf31cc1d0826d14be2a7a4b8c4e7152633a4540818102020cdc1778ba301fa359427d8bbb0a2228bc1af83611abe2adc4b88cd101ee01a45fe8a430536) (ReplayFast.packedGroup 5 0x343c5478b050a0a143c6af827115260bbc2068aef07ca269c02689c11721269e287840d05de359c6098c0512fa269a547c1011abe359c6878a93151e13cc14d80f718092a3e1778aa509ee280427e8d5f04e209b468784e7005e012c5478ba3160625146718d41096a01b42838c6f01de13ec6298505003626244c14ba383ce2c0a500cd5f04e2343c2738a9305de28042878b05081a14145778ba316ee359c0928cd109f63594072804b199a13ca500c2ef1abe139c09280ef19a213ea6afc271154a357a687c4e71a1e0bbc68a4c51809e066c5814d0f9a1e2a4c23081010a1d343e17786f9154a1c9c27b8d0f09fa31445008a57187629343d38a9308c22444287846908ce331c2738abb0ca6357c07780fd01ee359c27d87850fb628bc55b876f06c62d445298abf13d209b43be851116c2328c61f868516fa07f40fc871b13022f3447d88bf1236299c3768bb315721dec3808be917aa1c645748d3f194a1de440d8be717962f8c5eb8819105e2fe44108bdf16c60c6417b863b15512f7e6288a010efa2df45e68bb30df22d44651871b14ce1dec5ea8ae9194a206c61d8a4d0d0a260437687010e3234fc3bc8be717c62f5c40c882f104220a4422850514ae2afc4f48bcb17be2a4c622829b09e600bc025801b196625144ee8bfb109601c40988b7b12992fe655284f71526118428782ef09ce03bc27d8bf917da13cc0258bc695770bbc54984610a1e139c07e8aba9a1f343c27382ef1a29343e54984610a1e0bbc687851101fa2b62687cd0f05de2a4c230850f09ce2be449c80ef09f52be655281ff1abd343e1778a9308c2143c2738d0f04e20de41ac80eb09f529ee58e81d909752a9654982931549318e631850e954b2a4c552850f06760bac2738d151526139c2188aa50a1e118453d8af918ca0cec1758bcf079e2aac4bb84bf0a0e32c45998c2b1a5a13ec07889a096670d5c0788c14979f2f3c5498aa50a1e11846328b3316052f3e57c8a93154a143c19d846108620bac2738bcf16ba32bc16f4b339526139c2188aa50a1e29ec57c846118ca2ccc19d82eb141234146ac82df1396141c6398a3f14e20d5c6a14b33952611845998c7318f634645f74c659526143c19d8c6495f3139c5498aa50a1e0cec1758d1515f229ec552850f152613f454d84e708c210c41758ce7097e2c745d3812516ba3384618807f19ed2d765498aa50a1e118419d8a7b04c203c46024cf795260cec23089cb19c233dc5ae8c1501ba29fa5d3c4e715262a942878461086213f457c82eb19ce12fc58e8bef14f62a6c19d8b050a0a2e9c5b38bbb1606251466a8aab033e067403685070742))) (q (q (ReplayFast.packedGroup 4 0x2e7e2a8850f173e1422549ccd908621422624c9c7159e31242748a7905de14224e7c9cf024629e266cccd915252bbe1e68a92932b090c54949c784da2a4a58ac2391525343e0788d0f09fd318e1018509173e143a624c509024a2832549c4f5152613fc62480fd0a1d31262848c49152613fa66cc3cd096930265498c08989328345cfcb9f03f6137c0928c48973f10345cf8510941b334c07e80f11419334e07e8acf0a1e137c07d80f101d214fc27c84fb081a334c66c8c63162a271c4ca8aef182630541498c6d19d213d45528ad295df143c26f840d15de144466c8c63138e2c6427c82f3063a13f454d8a7b14c20b1c14e8b13168d271e21389c6954b0f1c55249c78856271a577c50f08da336268acd1509fd3366287833519b1343e68780f1159e34542844d0f952609b427a4d1585de139c53c4a938a122b3c2738a9305de3452552c49f097d2a4e5498aa51a1e33a42738aef024a2ada687c4e715262bbc07e8ab695df2bbc07a8d0f1abe359c5498c0512fa012c14d84f292fb343c6af8d67180a304c4be8aef09ce2a3c2878aa509ee09b46398a0103ce2e8c5928c710a0e03b41d08b4109f5280655284f7140231cc57784e71a1e2a3c582850f04e209b46a084b5136612e42838c7114ee2c7401c8c51031e2ddc5c74aef89ce) (ReplayFast.packedGroup 2 0x15442874c67989203f42874acf959e319a624cc4909fd2b3e62480fd09fd2e7e26f8509173e13fc56789c71a292e7e5cf8c63141a14225cfcb9f09fe271c66c8cfd152613dc6878acf139e29e46048ae1180929e65cf84ff1a1e13e456789c714f2336457784b9132a2c544c9844d0a112e7e5cf8a0d0a11)) (q (ReplayFast.packedGroup 1 0x343c2848acf18c613ea687c5091a1e271c5064d0f88c2343c27c4acf881a135c5674cd399a63122506ca0d1891318e0748c489a2b07ec62449c79892) (ReplayFast.packedGroup 0 0xd0f159e14446338509173e34546694acf98ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000200000000100002000000000000010000000000001200000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000200000000100002000000000000010000000000001200000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000200000000100002000000000000010000000000001200000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 57, 60, 112, 169, 188, 225, 253] 0x2000000200000000100002000000000000010000000000001200000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

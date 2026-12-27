import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23a4728a9)) (.fork (leaf 0xea1b432863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xb4561234)) (.fork (leaf 0x1171a1) (leaf 0x1847012aa)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1021fc3e861) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xccd92242)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c628c31823)) (.fork (leaf 0x1a626c4a893) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf5de43c6)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3d83f0768ea1c83305606c)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xbf57723a)) (leaf 0x16e29c51827))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15222443885) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12a8a4)) (leaf 0x38c3986b0ce18e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd7da8248)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1722a44c889)) (.fork (leaf 0x17626c4581b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xffdf825e)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 2 (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 60 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 19 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1d638c658ab)) (.fork (leaf 0xd219424829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba56d2d8)) (.fork (leaf 0x15a2a452885) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5d03a)) (.fork (leaf 0x12621441803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe5dc4386)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23dc5c879)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x19a32c2684b)) (.fork (leaf 0x1aa2d44a885) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfadee25c)) (leaf 0x3b03e0700d91ac3504c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc5d84306)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12223c0880f)) (.fork (leaf 0x19a23445885) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf15db3b4)) (leaf 0x1131cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xdbdb035e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023f4788ed)) (.fork (leaf 0x1ba2844e81d) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0xc21742c821) (leaf 0x106605262)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 18 5 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 24 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1de3b4758e3)) (.fork (leaf 0xde19c31827) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x11b886)) (.fork (leaf 0x1c62ac51883) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1021e430841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xe2dbe24e)) (leaf 0x1822e4588a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021e43b869) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd0599244)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xfa1d41e835)) (.fork (leaf 0x13a25449885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf85e925a)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc257d23c)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x9a11406805)) (.fork (leaf 0x1922a44c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12b826)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd9dac248)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4588ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10915f) (leaf 0x1035ff260)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61bc35863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbc5712e0)) (.fork (leaf 0x1ca2d452885) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x73)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1298a2)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce38c33863)) (.fork (leaf 0x13a26c4988b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfcdf225c)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x10a175) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc958b240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148860))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf3de03be)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb155b2b4)) (.fork (leaf 0x1be2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x10960b414)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 25 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23c4748a9)) (.fork (leaf 0xde1a433863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb5d642c6)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1021fc30841) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12781e)) (leaf 0x1822fc5c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x106a0b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xced96242)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1a626c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf75e725a)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc157b2f4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3205404805)) (.fork (leaf 0x15226444885) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xed5d3254)) (leaf 0x1d2364648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0xfa1d43685d) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd8daa248)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1722d4548a5)) (.fork (leaf 0x1422744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1015fb260)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 23 2 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10a169) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbb56f238)) (.fork (leaf 0x1ca2a452885) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x64048)) (.fork (leaf 0x14a22442805) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe75c738c)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023e4748b9)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xd45a1246)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c2d853)) (.fork (leaf 0x1722844c819) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xfbdf025c)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1ea1e43a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12c828)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x119802)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x108609264)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 66 [68, 82, 2] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 21 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 25 2 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb85692d0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x42004)) (.fork (leaf 0x12622c42883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128820)) (leaf 0x1822e450841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x1f21e43a869) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xd1d9c336)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xa213424845)) (.fork (leaf 0x16a2744a885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf95eb25a)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x108a0f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xc3d802fe)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11e22c0780b)) (.fork (leaf 0x15623c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf05d93b0)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x105145) (leaf 0xdadae24a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x104e02262)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 24 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf61ac3182b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x11d80a)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x7f07e)) (.fork (leaf 0x12e23c44887) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xea5cd252)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12b64f278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd65a5246)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xfddf425e)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x139842))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcb58f240)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19e2444780f) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf4de23c2)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdf5b724c)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb355f2bc)) (.fork (leaf 0x1822844e891) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10a60d418)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1d2394648a9)) (.fork (leaf 0xea19431825) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xb4d622c2)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1021fc3c861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xcdd94242)) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15229c14827)) (.fork (leaf 0x1a626c4b893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12d8aa)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0xfa1b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc057923a)) (leaf 0x1722c454829))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15224444885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba15429815) (leaf 0xecdd2254)) (leaf 0x1a2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x110a1f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0xd85a9248)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1722d44c895)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x130830)) (leaf 0x3b83806e8da1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 4 5 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1d21e434829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x11c888)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x43)) (.fork (leaf 0x14a22442883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xe6dc6250)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1f23d46c879)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x123896)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4688b1)) (.fork (leaf 0xf21d432835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xc6d8630a)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a24446885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf1ddc3b6)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0xfe1dc3783f) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x19212422809) (leaf 0xdc5b1360)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1ba2744681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x107607262)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 6 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1da3ac718cb)) (.fork (leaf 0xce18c23827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb7d68236)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023e4788c1)) (.fork (leaf 0x14621c42883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe3dc024e)) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1f22043c875) (leaf 0x126645274))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd159b244)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x820fc1e83b)) (.fork (leaf 0x16a25449885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xf8dea25a)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1de1fc3784f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc357f2fc)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1322240c809)) (.fork (leaf 0x11e23445883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xefdd8256)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12581a)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x151872))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x131832)) (leaf 0x1fe37c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xde1ac3182b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x15229c51827))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x7c078)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x145683286))) (.fork (.fork (leaf 0x106151) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1f61f43d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd5da4246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xf21d434865)) (.fork (leaf 0x13a26c4981b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12f82e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0xfe1e43b857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xca58d240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc216410819)) (.fork (leaf 0x10f18d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf45e13c0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdedb624c)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb255d2b8)) (.fork (leaf 0x1822844f89d) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1e23a4648a9)) (.fork (leaf 0xd219c31827) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xb6d662ca)) (.fork (leaf 0x1c629c51883) (leaf 0x188709610)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1021f43c841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xe1dbc24e)) (leaf 0x1822fc5c841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3e47b877)) (.fork (leaf 0xf21dc3a869) (leaf 0x124e42274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x122814)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1a62cc49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf7de825a)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e88c)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x11221404805)) (.fork (leaf 0x1922a444885) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d5254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd95ab248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1822e4588a9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x1025fd260)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fa3c4768e5)) (.fork (leaf 0xf61b435863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x70060)) (.fork (leaf 0x3105209411821441004) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a45c879)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xd4da2246)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1021fc3085f)) (.fork (leaf 0x1b22e44c819) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfc5f125c)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x120810)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x420740c815)) (.fork (leaf 0x19a27446885) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf35df258)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb0559232)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x108e0a412)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(filled h 47 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 25 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1de3ac718ab)) (.fork (leaf 0xf21a432849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb956b2d4)) (.fork (leaf 0x16a29451885) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x54028)) (.fork (leaf 0x11621441803) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe55c3250)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd259d338)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc216428849)) (.fork (leaf 0x13a25442815) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12e8ac)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1e23bc748b1)) (.fork (leaf 0xfa1e43a855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc4581300)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xba1340e80d)) (.fork (leaf 0x1962ac4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf0dda3b2)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xdb5af35c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x105603404)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 24 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbe57523a)) (leaf 0x15229c43827))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x18e23c43883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xeb5cf252)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x124898)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x13a25446885)) (.fork (leaf 0x1b62744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xfedf625e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23d45a875)) (.fork (leaf 0xf21dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x121812)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1422741081d)) (.fork (leaf 0x1a22844888f) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf55e33c4)) (leaf 0x1e234464891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdfdb824c)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11a884)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x15587a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10ae0e41a)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23a4728c9)) (.fork (leaf 0xea19431845) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb45612c0)) (.fork (leaf 0x1c62ac528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1021fc3e841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xcd593242)) (leaf 0x1e230458891))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x620b414825)) (.fork (leaf 0x1a625449883) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12d82a)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1131ed)) (.fork (leaf 0xda1ac2682d) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xbfd7823a)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x19222443885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xec5d1254)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd7da834e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1005f925e)) (leaf 0x1fa3744e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 11 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0xf21a424829) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11c808)) (.fork (leaf 0x16a2a452885) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x60040)) (.fork (leaf 0x14621441803) (leaf 0x142854))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe65c5250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1f23d474879)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x128649490))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x123816)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc21742884d)) (.fork (leaf 0x16e25c49817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xfadee3da)) (leaf 0x1101d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4748b1)) (.fork (leaf 0xf21d432855) (leaf 0x11d633270))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc6585308)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2744688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf1ddc256)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc788ef)) (.fork (leaf 0x1ba2744a81d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc216428821) (leaf 0x106e06262)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 21 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 6 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 24 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x1f63b4758e3)) (.fork (leaf 0xee19c31827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb7567236)) (.fork (leaf 0x1c62cc51883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2023f4788c1)) (.fork (leaf 0x12621c42883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe35bf24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021e43a869) (leaf 0x125e44274))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd0d9a244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf85e93d0)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x114a27)) (.fork (leaf 0x1de1fc37867) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x11e21c07807)) (.fork (leaf 0x1922a444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12b8a6)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd9dac356)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ba2744d895) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x10aa13) (leaf 0x103e00260)) (leaf 0x1fe37c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 20 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 7 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xde1ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbcd722e2)) (.fork (leaf 0x16e2a4538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xe8dca252)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xd55a3344)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d638c35863)) (.fork (leaf 0x1762744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfcdf23e2)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0xfe1e43b867) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (leaf 0x1e2304588af))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13225c0c817)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xde5b524c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x109e0c264)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 25 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23c474869)) (.fork (leaf 0xee1a433863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb65652c8)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1021f43c861) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12789e)) (leaf 0x1822fc5c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1021e43b875) (leaf 0x124641274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x820f41882d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf75e73cc)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1da1f43682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11e80c)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5209404805)) (.fork (leaf 0x19226444885) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeddd4254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xd8daa352)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1722dc548a7)) (.fork (leaf 0x1422744d88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x101dfc260)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 20 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1b435863) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd70238)) (.fork (leaf 0x16a2b452885) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x6604c)) (.fork (leaf 0x3105209411822042804) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2023e45c879)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xd45a1340)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1021e430859)) (.fork (leaf 0x17226444819) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfbdf03de)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x400788ee1d834058070)) (.fork (leaf 0xfa1d42a835) (leaf 0x11e635468))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xc8589310)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1a624c29813)) (.fork (leaf 0x15a27446885) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c8a8)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19214424809) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x119882)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x108e0a264)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 10 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 25 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1de3ac718cb)) (.fork (leaf 0xd219c24829) (leaf 0x10f617268))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb8d6a2d2)) (.fork (leaf 0x15a29451885) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0x14622c42883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1288a0)) (leaf 0x2023045c841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1141f7)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0xd259d244)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19231c24847)) (.fork (leaf 0x1aa2744a885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb3d4)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1e43a865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc458123c)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15626c4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf0dda256)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107145) (leaf 0xdb5af24a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1ba2844e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x105603262)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 20 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1e23b45686d)) (.fork (leaf 0xd618c2582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11d88a)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2702e03c04005006)) (.fork (leaf 0x14e23c43883) (leaf 0x144858))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeadce252)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd65a5348)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19231444885)) (.fork (leaf 0x1762744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfe5f525e)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21dc33857) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcbd90240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422444788d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xf55e3258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b736c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11a804)) (.fork (leaf 0x1822844e821) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x10ae0e264)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10c611420))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xb55632c4)) (.fork (leaf 0x1c629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1021fc3c841) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x105177) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xce595242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf6de625a)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1e23bc7586f)) (.fork (leaf 0xda1942682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10a20c02803)) (.fork (leaf 0x19224444885) (leaf 0x14585a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xecdd23a2)) (leaf 0x1d2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xd85a9350)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1822e450899)) (.fork (leaf 0x11719b) (leaf 0x150870))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1308b0)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 20 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 17 3 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x13583a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbad6e238)) (.fork (leaf 0x16a2a452825) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc3)) (.fork (leaf 0x14a23442883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe75c7250)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23d45c879)) (.fork (leaf 0xfe1f43d86b) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x820f418821) (leaf 0xd3da0246)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x14226444819) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xfb5ef3dc)) (leaf 0x1ba36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x400788ec1d034058070)) (.fork (leaf 0xf21d42a835) (leaf 0x11de34466))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc758730c)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a24446885) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf25dd3b8)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x132834)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 18 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1da3ac718ab)) (.fork (leaf 0xf21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb8569236)) (.fork (leaf 0x15229451885) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023e478881)) (.fork (leaf 0x10e21441803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c124e)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xf21d434859) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10613f) (leaf 0xd1d9c244)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1021fc2083f)) (.fork (leaf 0x16a2744c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf8dea3d2)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1fc3782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc3d8023c)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd212414809)) (.fork (leaf 0x13623c4688b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x12589a)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1318b2)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 20 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3c47686d)) (.fork (leaf 0xf61ac3184b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x15e2a453827))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x7e07c)) (.fork (leaf 0x3105209411822042882) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe9dcc252)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1021f43c875)) (.fork (leaf 0x1762744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12f8ae)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0xfe1e43b837) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xcad8e240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x14226410819)) (.fork (leaf 0x11318d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf4de2258)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb636a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x10a60d264)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 25 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1e23a454869)) (.fork (leaf 0xee1bc33863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x11b806)) (.fork (leaf 0x1c62cc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1021f430841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xe25bd24e)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23dc5b877)) (.fork (leaf 0xf21dc3a859) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x122894)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf7de83ce)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe3c4778af)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc1d7c23c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x5a09406805)) (.fork (leaf 0x15222442809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca13422805) (leaf 0xd95ab354)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1422744d81d) (leaf 0x1736df5bc))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x102dfe260)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 20 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 55 6 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1e23b4728cd)) (.fork (leaf 0xda1ac3182b) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc571238)) (.fork (leaf 0x1ca2b452885) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x78070)) (.fork (leaf 0x3105209411021441004) (leaf 0x143856))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x18220420831) (leaf 0xd4da2342)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ca38c32863)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x108175) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x120890)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1322540c815)) (.fork (leaf 0x13a2344280d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb0d5a2b2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x10960b264)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 3 4 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(filled h 55 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 25 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f63ac718cb)) (.fork (leaf 0xf21a432829) (leaf 0x110619268))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb9d6c2d6)) (.fork (leaf 0x16a2b4548a5) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x5b036)) (.fork (leaf 0x14624c42883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe5dc4250)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23dc748b9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xd2d9e244)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xf21a42c849)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xfa5ed25c)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1e43a835) (leaf 0x138840))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc4d82302)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xda1341680d)) (.fork (leaf 0x13a23445885) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf15db256)) (leaf 0x3943a86d0ce19832c6108a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdbdb024a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1422744681d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x105e04262)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 9 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbed7623a)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3185309611021c41006) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12a824)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1fa2043e87b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd75a7248)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19a31446885)) (.fork (leaf 0x17626c4981b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xff5f725e)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf21dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x121892)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x10218420821)) (.fork (leaf 0x340580a012223044010) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf5de4258)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1021fc3e879) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdfdb836e)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb3d60234)) (.fork (leaf 0x1101a1) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x133836)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 2 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 1 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c7f38a549fc73f8c7f28a409fc73f8c7f68fdf145628b45118a25142a28044fd894d13f93fc67f88fe71fd63fbc7f08e4715da38f45668aeb15ae2b5452a8a6714ee2a1c54e8ab7152e2a645468a8f150a29d45328a531496293407985d1123538f67f78fe31fca3f9c7f58e471fc23c3471e8fe9153628ac55a8a41159e29545588a67152e29dc5434fef9fde3f845444fef9fde391c53c4fef9fd63fbc5344feb9fce3fac52c4fe79fce3f945214fe79fc63f9c5184fe39fda3f8c50b4fed941e3ec45084fe99fd22af27f8cff11fc2391c7f78feb1fca3f9c5688ad3157a3c3455a8e3d15362a2453c8a6914b2290c5178fe9944625545124e3d957a2a344b78a8e9e1b2af4551897315493fc67f88feb1fde3f847238fe51fc62ae455d8aa3154a3c345218a5914d229e45448a9b153a2a345438a7714ce29545208e3d142e28ac05f8a229c7b283c71e8a109e1b3f9c7f18a2f1462289450b8f0d14213fc67f88fe11c8e3fbc7f58fe51fce3f8c7ef8a9f15422a345448a7914d2295c52c8a4b148628bc5188a23143200544fd8a009fd73f947f58a449fcb28e47d98a3a9fe33f847f88a8a9fc329f47de8a7e9fe3391c7f88a7a9c8f29b47da8a6e9fe33fbc7f88a6a9fdf3fbc7f58a5b14ba292c5228a391c8e28ea7f8cff11fde297a7f8cff11fc229227f8cff11fca28da7f8cff11fd228827f8cff11fda28327f8ce311c5e27e27f7cfe11fd6291a7f0cfe51fc228d27f2cfe91fca287a7f4cfed1fd2282a7f6ce2f1c5a27da7f5cfe11fce28ca7f0cfe51fc228727f2cfe91fca28227f4ce2d1c5627d27f3cfe11fc6286a7f0cfe51fc2281a7f2ce2b1c5227ca7f1cfe11fbe28127f0ce291c4e27c27efce271c4a27ba7eccfd91bb53f767ec8dd89fb7375c7ecc9311ba93f367e68c849faf3f346414fd59f9a32027e9cfcd18fd3f467e68c7c9f9f31ec7e6c92518f13f2e00489b300153f2600489b100153f1e00489af00153f1600289a9000d3f0e00289a7000d3f0600289a5000d3efe004898100153ef6002896b000d3eee000896700053ee6000896500053ede000896300053ed6000896100053ece000895900053ec6000895300053ebe499892712893eb6498892512853eae493893312813ea64928931127d3e9e410800a9f4b207c0054fa3903a002a7d0c81b00153e7e40c800a9f3b205c0054f9b902a002a7ccc81300153e5e408800a9f2b1fdc0054f938fea002a7c8c7f300153e3e3f8800a9f1b1fbc0054f8b8fda002a7c4c7e900153e1e3f3800a9f0b1f940054f838fc6002a7c0c00b0fc200227bfc00b0fbe00227bec00b0fba00227bdc00b0fb600227bcc00b0fb200227bbc00b0fae00227bac7b1000d3dce3d780069ee31eb40034f6f8f56001a7b6c7a9000d3dae3d380069ed31e940034f678f3a001a7b2c79b000d3d8e3cc80069ec31e5c0034f5f8f2a001a7aec793000d3d6e3c880069eb31e340034f578f16001a7aac0070f1200127a9c0070f0e00127a8c0070f0a00127a7c0070f0600127a6c0070f0200127a5c77700053d2633680029e8f19ac0014f458c26002a7a1c61100153d06307800a9e7f18340054f3d8c16002a79dc60900153ce6303800a9e6f18140054f358c06002a799c5f300053cc62f880029e5f16340034f2d8b16001a795c589000d3ca62c380069e4f16140034f258b06001a791c581000d3c862be80029e3f15ec0014f1d800615e40004f1b8aba000a78cc55b00053c5e2ac80029e2b155c0014f138aaa000a788c53d00053c3e29d80029e1b14e40014f0b88760022784c43900113c1e21b80089e0b10d40044f0388660022780c43100113bfe21780089dfb10b40044efb8856002277cc41500113bde20980089deb10440044ef3881e0022778c40d00113bbe20580089ddb10240044eeb880a0022774c40300113b9e20080089dcb0ffc0044ee380120ff40054ee180120fec0054edf80120fe40054edd80120fdc0054edb80120fd40054ed980120fcc0054ed7871e001276ac38d00093b4e1c580049da30e240024ecf870e0012766c38500093b2e1c180049d930e040024ec786fe0012762c35d00093b0e1ad80049d830d640024ebf86ae001275ec35500093aee1a980049d730d440024eb7869e001275ac34b00093ace1a480049d630d1c0024eaf868a0012756c34300093aae1a080049d53001419f80069d4f001419e80069d4b001419d80069d47001419c80069d43001419b80069d3f0c9c0004e9d864a000274dc32300013a6619080009d2f0c7c0004e9583c20002749c1df00013a460ee80009d1f076c0004e8d83b20002745c13f00113a2609e80089d0f04ec0044e8582720022741c13700113a0609a80089cff04cc0044e7d8232000273dc117000139e608a80009cef044c0004e7582220002739c10f000139c608680009cdf02140024e6d81060012735c081000939a603f80049ccf01f40024e6580f60012731c0790009398603b80049cbf01cc0004e5d80e2000272dc06f00013966000806d0005395e000806b0005395600080690005394e00080670005394602880009c9f013c0004e4d809a0002725c04b0001392602480009c8f011c0004e45808a0002721c0430001390602080009c7f00fc0004e3d804a000271dc023000138e601080009c6f007c0004e35803a) (ReplayFast.packedGroup 6 0x45de3bd892aa2eb03244a480cca2e724b41978e3ca2e308c448f516f894226d424e516d901e20248b5c49d126945a648f8e671cc208c28b3c24d12414596419892ea16f42dc49b5009829240228b1c6790cfa1a1448e81490395458649582cb0629457e1d3892ca2bb09ac1d384d2a2b7118443e8934a2b324ac19582c10629455e48e86b7126a00ac0c59017083e10647418faca2ab24ac18b89a30635454e49c827d08ee41b28a8c91b0bda26f42f5514f839607547418eff1f59453607f891a9cff062c0a58e7ea29702540448fa8a29309f4139827f1272248445a8900a28f1b3449a5145927222d437a890b1201450e1778928a283246c2f689c30bdd44fe2868269056144f622484d6a27721244228faea27308bc48f51378b5e16dc49e509d8c66427289ac98b056544ce4978937106621c447588e0a26319c433b893ca25f19d4497512d923215b4392852aa257212c4238faea253263426c5127923e0a4c88f5125829a189c48e51238d0e2482890c18d1239447e116891ea23b137449b5025925624a43939024a223444469a511ba22234ca887d10f1b2d44668878d98a22f444469b5115a22234e2889d10f1b3544466978fc31a61443e6c98fc91b2942e632690b8a1ff247c13e90fea21b24dc1ca84d91da20faa885c3b9072a0faa86ad0d51a99442686a8d4aa20f43546a75105a1aa3542881cd5f07963582880c6f30dea1bdc48f893921ff11dc11650fd9e9619f480b50fb923a07a480b50f99f8e101a87bc6eb124143d62c9859f1f5543ce11a891ea1e31f0c3e08937076624aa877cfc108ba0d32874c4751f8643a2876c18f123943ae2dd80ed124143a61df835ea1cf134c49b50e585e624a2871c37106ce3ea2870c3771251437e1b783651f51437626c8936a1b7135449b50d98c7605bc48f50d7834a110c0e650d59a8e3f146a450718caa41c2869c41d080d434613e82baa19f248c09682b0a19b3bec78281d29dfb3bf478481d2a19713cc78084f6a19307cc12d8216a18f1094407891ca18b21a44338f8d1f2e3eba861c9190132054400b50c1907e237285fc7b50f723eaa85ec91d028a056480b4f4b83da19fc48e4f499272240447f8f491e9624f285dc8ff127142e63248faea16f117426950b59cc242ac75783e4a15b3f1c41790ac9cff24740c5818d1cfe3bd677a8faca16715b43b750b1805e153c48c50af8d0224ba856c7310fd542ae71e83e51d823b1c7d450a9923a108c853c03503154296434892ea1470fac850c9a31c79427e424892e9ecb3d947d5509d8c723eba84dc6c90d6e248c139891ea133192c3288faea12f0acc4ca82b0a12b14cc48c5093911e223448f84831271424649683e5211f0e9c1d1891b0ae224aa846c62d0c323eba845c93710ee2392844c02b0132031a843c45f08d242164728936a1072144497508182aa072a83fc4ad118624e283ec1d320f706740d28faca0f324e449b88b1121624047cb88e4a0ef00d4494507580c624aa839c4f9127141c632b81a11f5e3f247d6506f86da0d8c7d4506d89ee24e2835ce231c6541a67108e329f773eec68450679f76341a832cfbb1a09418e7dd8d02a0c33eec6805007a00e2f0a82fd007178141768038bbea0b7401c5de5059a00e2eea82bd00717713fc67f88b4e9fef3fdc59d50559fee2ce2829cff7166d41467fb8b34a09f3fdc5994ff39fe62c52826cff31625412e7f98b10a0933fcc58750479fe62c327f7cfef160541167f78b009fd73fac57250439fd62b8a7f3cfe7155d41067f38aaca00b4014549503fa00a2a427f0cfe1150540f67f08a809c8f391c539503b9c8e29c27f1cfe314c53ffe7ff8a50a0733ffc5274fe59fca28fa81bcfe514793fb67f68a14a06b3fb45094fdf9fbe280a819cfdf140140c671289eca05f24cc44c502d924e1d7a815c9270e8140a64988484a04f24c42365025924a0b5a811c92505a9408649282d2a03f006c48c501d8d0e406c23b891ea0371a1c34790198466247a80bc1931239405649182630569404e059809306d20332808c6350c7e3eba807c92905820cac177500d916a2382805c835106e051c804c1e903953eee67e8fbb19fd401e5da8fb9176d38f61f3892c9fdf3fac5748fef1c79400605a80b7123e3ea42d28fc11f553fae7f38feb20013fbe7f58fef156d3f9e8028fe715293fae7f38feb153140165468a8f2007025c48d859d013a2462800cab315922b2c7868aac9fcf3f9c7f08a849fcf3f9c7238a749fcf3f8c7f38a649fc73ffc7f18a529fff292c5268ff980ca246c2b7806112313fc67fb8ff116793fde5978fbf16613fc67f88fef1fd62cac58c8ffd1fee2b3455a8ab715462a5c05e8a8c9fef3fcc7f88fe31fce391c7f58fe116563ff45968b151ff62c045738ff714a629947fc8a75150a2a627fecb1b163225dc55e4ffb96362c64577897d15e13fe67f18fe71c8e3f8458d8b1915ce2ba456a8ad715922acc7fb8a5314ca29d45428a95151a2a3c07785c912353fde56b8ad516362c645258a4d01e2172c48d4ff19fe63fc458b4ff396123edc5854ff19fe23fac7f78b05160e2bbc5788ff3152e2adc71e8ae71feb2b544bd8ad69c7b38f45664ff395e22bbc5468971151d3fbe7f58fef15393fae7f58fe1150d3fae7f58e4714ed3fae7f38feb14cd3fc67f18ff09fcf)) (q (ReplayFast.packedGroup 6 0x48bc6f05309a45e378a918d2311bd54c1e9188deca4c349847005305a4c2380a981d271179d4c069388bd0a5ff306461052fd9832308a97dcc1918494be66208c48a5ef310462552f598823132979d26f18b14bc69378c5aa5df49b469552eda4da34b2975d26b1ab54ba69358d5ca5cf49a46c852e5a4ce3692971d2651b5d4b869388bd2a5bf49bc62e52dda4c238127fbcff716994b6e9178de4a5b348c46f74ff19fe22d9a96bc6cb12394b568fd83cb12094b4e20c816503214b467628eb90199424e23c909312694b3e22884531f594b3641b883320ea0732965c837106641d40e552c98e5620c43f552c78a36145449e52c5806a00dc3a752c380c611240e552bb923a030495d52c1924202cc11092bfa3ae093295ec91d019e4aee10d8192a57324bc95bc77f250d4ad643381e90d022472959c92f106a19e443352b1a006166406392af80562462956c6230c3e246402e9080a55724e47ad8f5f11fd4aa62508934a54f18c430e8faea54b0dec49650c7a18e24ba951c54d0aa62464950c091018d4a163119285123206c48ba80911cf6031c0858e351c9a24ea94fc49b12693fbe41a8fef10cd4a76198832b2512219a94dc867125d4a6636482b0a51b1ef494652979ff2018c2f352959f223eba949c27d12714a4604f8fa8a51f3f247d7528d9066239a945cf3b1f5d4a26419892aa50f24b409683e4a50b188c30f8627123201740e652838b7243da940cfa31f5d49fe4338801227545fe8bf84e112053ca67938f2921ed49f62d985b91f5549ee31490aca2b324ac02f9158a4f3189430a913aa4ef14bc48c52759ff215ac2b89159123149ce13f8705123d411649a842309353fbe33d892ea0670fa44964fdf85ea0bf449d4ffd8d6624727f9c4a909ed3f964ea86aa9fff038c7d44ffba3ba24e27f4cfe915893fc67f88ff79fee3fec7f390051fc2391c7f18fff1fca3fb45148a231fe62c9c58c904101822a8a7fdcffb1fd63fcc5938ffd15893fee7f98b29209a2c9c7fd8afc9fd33fa47869041158d3fa67f48fed14523f947ff8fe31c8e3f848028f0d15513fb67f68fdf206227ac4f4903313f6251c4fe4ff39fe63fbc8218ad715aa4114577897b15e149c65e28f4b178d49be937892124e2248c6288277189d49be937893918a21c0c627527198a24724627526f98a24714627526d9a463f04692526b925a49ac48d8d550752354a935cd5521e2354a934cd891f8e362a933cd9f125e431c6ce52659b4e3f2c6d45261a4c2248493289371bfe41fc6fe52659bfa37fc9309263917a2482930cdff231a37f2917cddd245e24dc4428ddea463379c6f49231247345fc49c5231a46248e449a525f9f5247741de91eea4bb0e9c1d491eaa4b73c5c787893ca48b456c922525982d2058449d5257990e1c9c64452559936327439f87371279494e05680b1127549460a881cca49f022c04d91dca49b00ac8ec524ba3aa4482924c9210b7e1a3487b52478a9a2462922c8d909a5490e01591751d82473a920c92b0ada1c943ba523f9f8a3eaa91ec4a308ee480a91dc6890406247a91ccde708f237a291bc91b04ba47d408152359c2a3862919c477094548c66f390931bd148be6ee915b1bbd48b649b87bd23d548ae49a8379093948a67b48faaa44f24d423e849ea44b22142659084a447093c490522192461444158521f82b6055c49d521d82ba05ac7d65177865e45da90dd1ed139e21c290cc4451f59485e28591f8a42b051c0e952138a2224d2908c1d512be074a907cb510c762d4a8f0d1e103a547d603191f4a41b24bc86391fca41724ac3b989d90ee148261cb83a11f51481e1bb8035018d48162958918a40724e48bf91faa18f202c8638934a4033f947ff51ff926a0de425051fd90de24ba8fdc901127147e61ba83e4a3ef321c3998c88a3eb24ac7fc805d0eea47ce3928918a33b467449751f187860d841f651ef920624e27a5c1f11e96248a8f6c86b125d47ae4708936a38723f449c51c9a392470a8f4c937072a134a8f3c46908be47964718936a3c724ac18c8951063947864a781cea3bf1bd437c892103e6247a8eec3b9077e3ea2885c5012215476e8e090df23b3473c05980c8a3af035c06f8fa8a3ab05940ac8faca3a720d441d91d189ae24da8e7d175018e25a48c751cd926a1ac48cd891f239711dc24e51c9851a1bdc49051c7874e24b28e2c2850526248c8e1c6fb123d4706054808b019d422e49b88b5120e422a8dfc9230a1209f415951bd926a243444588aea3771cd439c9136a373244c41a88dca36f0e4c1dc83eea1d7039c8758fa8a36b0b6c22c846ea3671bfc37c891f02b207fc8794e4592560c54722831ca363057c0b1893aa35f247c8b882330162057c49d51ad8b2a1a3435551ab923604044b68102a353246429a89bb0a59469e015808b019545fe8bf8897123d469643889d110d1468e48f8203046546864138faea33f0c54495519d90de276c435519b8d9246661bc8934a32f05cc7d651958bde246a8c9c935016602a47d4845d06e61282891d123123d4646045918f81363ea28c6d18b097624e28c5c8b7118624dc25a8920a30f461c49b5189926e22c48c3c82311c946161f5892ca3070c5c495518186f224b28bfd093090224d28bec10912353abe7578ecd1cc63ea28bdc3bf20d945e689d912b20e5) (ReplayFast.packedGroup 6 0x48067f19200a5bb37ec96e50579bf24b72982cdf7260949866fa92609fb3374c7ec53279ba23f627eecdcf1fb94c966e68fdc9fb7372c7ed52e79b024b9a981cd7f25cd4bb668c92eca603345c9764fbb99f63eea970ccf91f75419e67b9066a63333d4833506599e64192937ccf120c9418e6779062a62f33b4831506199d64182979d2f319a94bc69788cbca5e74bc465c52dfa5be328a978d2df193d40ee81d8c8ea5bf40ec6454fcd98ee3f3288dcc751f993f5e6398fd6a22331c47eb4fd598de3f5288bcc6d1fa93f4e6358fd29fa331a47e95115a22a3f427e7cc651fa140ee81d8fcea22b40ec63352f5987e4bd2884cc3d25e94bde61d92f6a1ab30e497b52f9986e4be2883cc3525f14c6e619931aa63b30c498d5105a20a4c7298acc2d263940ee81d9314a20b40ec61752fb982e4bea988cc1525f54bf660992fca4d7304497e52ff981e4bfa975cc0d25fd4c866059320a647302499052e9a5d24c8a98fcc05264540ee81d931ea5d3301c81dd03b17d1443e5f6903ba0762f6288cd03b17b9401e5d89006a2272ecc803505f975e417a933cbad20bd41765d5905ca61b2ea482e505b974e416a82ccba520b54b969729058a4e32e8482c503ba07649c2972cba3207740ec5c35265971640ee81d8b6ca6172dc481dd03b16a94b8e5ac903ba0762d0a828d03b168d41565929054a0a72c8c829522fa45e4142827cb1f20a140ee81d904ea45f40ec590504d95fe4132984cafd2099412e57d904aa0932be482552dba5b64122823caf5209140ee81d9046a5b72bdc81dd03b15b13fa681d8adc9fcf3f9c7f45041a0823fa281dd03b157d48c6561903ba0762a9a900d03b15553fb67f69200a0d3387483453079c3e41a281ac9e920694b664f590349fb33f6496c4fdd9fba4c1a7edcfdb24613f667ec92da9fbb3f749844fdb9fb648ba973d2e725c54c3e987930aa4d349a493252e7a5ce4b92987d30f261949a69349266a5cf4b9c889530fa61e4462934d269221d4b9e6c392e6a61f361498752699b0649a2976d2ed25d14bbe97792eaa4db49b49355313a6264c42976d2ed22094bbe9779106a4db49b486a5313a6264422976d2ed1a894bbe9778d42a4db49b46a05313a62634fa976d2ed22294bbe9779116a4db49b48885313a626446a976cd2125d94bbe68f92eea4db347493653139a364c4a7e7cc631f9d4bd697a92dea5ef4bdc97852f9a5f24bca98dd31b262d4c7698e926ea62b4c546159318a63f300c98f5007a00e4b8282fd05f2601417682e9302a0b7416c9925059a0b24c9a938d271173e415a827cb1d209d411e57990469fc73f8c802503ba07640fa7f1cfe31fc140ee81d903c9fc73f8c723503ba076298481c8a27206d40d681a903113fd46368c69262a78f15442a99003018d4ab643c915ba2b624da835ce1b20d6385c70a8e1320d2387c4dc8e1ca50b4a14956523da47a24d2960c21b2581455e3599156a6674ccc49b52c98c5e4b2295ad2b5125d3fbe7f7892e9cff39fc48e51cd8d924732862d0c5125d4436886892ca15742ac49652d3a5a62472958c59725614b2e41a92caa547154495151f1a3e224b28aed15d126d46de8db892ca42f485c496513fa27e248a869cfc721a54f167fc8572a16b42d449653c3a01a24da8bfd0030145496e86384269e8f3d1c92d518ba31645fa8d2d1a5125d45be8b78934a217442c49650cba19624e2874c36321d14f067e28390a77f3ef404353bd9f9610f29ddc25112414ee61258920a76f3efc0a053b5848e24829d9c6ef12414ec67dc866ea75f21c449753ad8e3e248a9d5c6e712414ea63748920a74f0bc449453a5893624d29d1c8fb12714e8647c8938a73f17b448d539d803224629cdc19112394e660c5891ca72f22bc49a53958dda24829c9c6af123d4e462f4891aa71f237449b5029a12640a29c6cfbd0b1d40060559000a7173ec429f4fb79f6e046a9c4c4f512714e1e1248920a70b13ec49c53838eea24aa9c0c75712514dfe7e387eaa6fb14b448c537b91be24da7dacfb500e94de61598922a6ef0ae44915375856e248a9b9c49f12694dc62518934a6df0ac4491536d856a248a9b5c3ef12594da626d8936a6cf17ac48d53658bce246a9b1c53512314d862988918a6bf040c48d535d8c8e24729adc10512354d66083891aa6af0c64495535587ca24b29a9cfc106994d4618e892aa69f0fb4496502fa12640ba9a6c01712314d2e436892ea6933ed42bf53478eaa24a29a2c75112514d0e3a989289f231d3c4944fa39f463e429a0c92f065e0cac43387ff125141c60d690709e7b07e4349891e9e77248479d8f3d0dd94cfe130815103954cf63b7892aa0ff463483f8920a67720c489d5339815202cc7d453379f821e3a99ac27304fa248445a8938a66709cc13e8921201a24e2998c84d109e24f2997c80d10cd4cb649a8507251711dc9544f919f224a2a91cc6b31239424e8499238a6573ee40f153298c9a20ac3344fed9fda28a2938d27117914c9e9388bcaa64b49c45e6532398323072990cc19183d4c7e60c8c1aa63b3104622531b9882311a98ccc41188549be9378c54a62f49bc62b5315a4de314a936d26d1a514c4e9368d26a4d749ac6ac5311a4d6355a934d2691b194c3e9348d8ea4cf499c6d0530da4ce368a932d2651b554c2e9328daca45f))) (q (q (ReplayFast.packedGroup 6 0x525c0f4892f29124ddc096892ca913526449181e9126a24dc43b86b72136247c490933504fe09f4a419489210a24e43db87bb106e402c0e59009029a24648d6949b1f554f4e6558cc319c24c6468a93d3260635ec9898d1324de336c66e8cd1199e32fc17f8ca51f52327416f8c9a9ee33dc479354a19abe35841de83c31f51509e01a94272731527e5ad904f16a6411c3568aa51fd952763208faea91324dc1398921266a24e4939893529064a34842892b2912526e445949310aa4522a4cc92303d224d448d812126de4ddc4cb893929321adc48f5499923604840f48937266a09cc49088772116461c419882d259624ac0a3814d00c645348018fe50d163ebc89d88892291525e49a86cd123946f649a879f237952564959357233e0af47ef4e97a306467c7278e971275524e49c92ab2379524645a91e4a907520c49b548f923a44ec30b8fa30ca6523a7efc0b1015a3f7c99c548fa6ba15142a09330a91b36f49678dbaa917110c7d654899ff2018c02f9489123552163db87bb290952263db87bb290f2464a42c91b1f5649f42c89194a9074cd48f251f1925a0ddc8f8934f077a3ea2a40d0f5273d51fe2de85b51f55430e48c802d0582017c861547d904620b484e547b86564d3aa3cd03d27a951de64382c3191151d65c281a7170551ce95a936ea8e3026448c51a3a036468c490546f9236475c9ad546d8dea477c490828d203151ae32b86551f5d403e018900ea497252c0a7924a9cc339847628fa8a8d3246c93e9194a8cf36f46dd845708aa24eaa32ca23006e2892a31cbd524762f5aa30c6312159517e6de912b1b7551765a9816716a1516e490819d03fe4eeaa2cc9191ff2018c9028733125551260d19448a8af02ec05c8fa8a32f45dc94d50d9a1b2465aa2acef31f59514e56b80e115a9514689d9202a89f14649984f379e6e3cd49ca4f658c3618bc89d5423a84647f2793cf271ec951368bb832b2536201c494544b9e8644eaa24c0550399511e8ea911ea88b246493b89bf26c550067fc9400a887248483893a8a8831c8c9bf543fa12644e2a10d177284150f649c8825105e3ebc89d943ba14a3e2c8fd543988fa45aaa1bc8251f5d50d66af94191ac150b67fc806300ba50b2a19cfaf0d1619249ca5431828e072aa17d3b71f5950b69028725125550ae7d7913b111247eaa0cc7d1283150a60a38216a84f108420d8faca84b36f44288dbaa7633cfc28d8f430a2a4b1c99893b0a84727748525421a18e4a6aa0fd217125150764968fa920de0f0c8c250f9859e43e2a0dc92d230a267481953f78ef224aa7f5c90f227647b2811c92b12321ccc171902306663fac19a4e79925a39e406993f6a4b3487c92c8faca8331f347d550758e4a41d2a0bc1e90575505649090712729504e7688fa8a8230f1c1e6893aa81f33443ad8ccea81b32bc65593cf198e330c66f8cdb2632502e9378d151a264f4c9898d7b2605502623f916aa7ff4ffc48e5407832a3eb2a02c4a70962500e49c86f51241500633281caa7ff47549cd5383a67a4e0c7ab8f6b1f554ff689d91fa9d4f3a9c752893520de4fee23f92a8a7f324b48ee93f7a0de46129fac36926e541868308d0ea5e34bc466c4fe399763362917ccbb19a53f3e6468ca0a07740ec6534fd3991a329a98ad3151fa544168828fcea6434c547e7510fa21e4c82828cbeb26414c7e887931ea6172fac98f52e5a5ca2f6a938d27117b549965b78b88a2332dbc5c75115968a2d5a827cb4516b94b6e96d904ea08f411c82752f3a5e64bc697892dfa5be40ee81d9115220b4414974d2e9221f443c88c92e5a5ca499498592e3a5c6414496d922ea5931ffc96452db9fd24b6a8dcd1b9126d3fb67f68fe2a7af3fb49eb4fe79fda3f9a9eccfed27b14bce7f692f2a5e33fb497852df9fda4b7a81dcfed207544567f69114a20b3fb488252e99fda4ba2887cfed221d44667f69118a5cb3fb497252659fda4992985cfed26154b8e7f692e2a0a33fb4828522f9fda48ba96dcfed25b548067f69200a4633fb49184fe99fda3fa29edcfed27b541067f69040a7e71c1c3e553f18e0e1d8a9f7c8530ec14fb64298742a7d7214c2bb53e990a6210a9f3c8c50f8d4f964628574a7c70f4c1e853e187a602929efc3d300794f7624484869fd7122416c4fe79fce3faa9eccfe715bd4f6e7f393daa08341049ec53d7a0824f5a900d20115b548c69188ada9fc73f8c56d53dba4022b829ecd23115c14f5e7f18ae09fd33f8c7f452dda5ba384282bd0571c214f5682b8e0e9fb3370c7ec53279b8a4c9a81ecdc3264d4b9e9738db8a6074c0c6dc52eda5da40f2980d30120794f4e9768d6ca7a34c046b64fbb99ca3eea970cce525c14f3e67192e0a79b32cc66553cb9962332a9e4ccb319993f367e68c98a5eb3f3464b511ba236325a97dd2fb25e94c4698892f4a2134bec8845263a6224422818cbe517f540de5f28bfca00f2e6480353099736401a889cb9b22253fc67f88b80a09b3fc45bf5043a08641327f5cfeb261148069008ac09fc73f8c56052319fc648c281cce131c3140d64fd90349c8f27f481a52d993f64b6281fc9fd25b14c3e9878db6a4d349a46da52efa5de40fa81ed2ef1add4c4e9778d68a4db49b49894fe1a4da359281fd26d1ad54c4e9898d66a00b4c4c6b14fe39fc62aa27f3cfe31fcd) (ReplayFast.packedGroup 6 0x9cc79d5333aa66144449654e9a9464d92a38d0b5019154ae48e8923296a24dc497952b28e253a440692b5125a1dfc28883792a5e4db4999950b123d53a6a388923123a52d4a74891b126e24a41be892d0a224db4a9993330d66247aa67c39d299d54ce3de9533125555467a18668a4e7069491150d3858a434a857c56b0cd23d0c9b154df836a2e72a38d50b126e51c4a5a8923125e2474a6f880d104620b4a9590af123e550c49c892d0a220de49b68273266a09fc939892111aa533495b90a524f244ec94a868b26ba4f1c355554f993a266c64d554d990e0b446445471923a1acc49b94b5124624bc48e94df101a54ac857891f2a8624e4a389279214a1dfc496851106f24db4a979272a8e352d4491891f2a8624dc497891d29be2034411882d2a5642bc496851106f24db4a388273266a09fc939935d299a4a54aa5d2b721495526855954793464612aa2d30b264151c6858854d28e2031aaa1c9230a0e550613e936caa7f09cc9b654dfa96a248ca6f936d0a2224b2a9ece65206954ee56b85bb15a954e65ef8beeaa6f2d4ca598b50a9bf248c48e94df04fa1acc48f5535970a41c45c154df926e52d449194df125624a41be952b054654cc497891d215e49cc359891eaa27431c404929eaa630bec9de50d7839a435c0ce8faca4e724e49398937104620b448e933504e6520c442953110ee215493c9512aa6754bc195892caa27544c9545531a66a24e49399203229222749544f3ba52a3cec8a48f951f5d54bea669354aa5b2a8c05a8aa4aa5752d4491936f0a2224b2a86c55f2a19486e90d892eaa5333444d08ccea4f7200493d55278b4a4e4aa92c9391f5e44ec44991faaa47068c02b81ceaa434b642909034aa3f4b1c8d454e9a9d2248c09094b503d2488449654f5a27653d49d7551d990e1cb4644551b925e3ebc89d87fb275d543e3ff94218e564dfa872c929084600d40648ec3274e2664872500da01a24daa88ccd1199e0c1417c893aa9d710647d654e7806a539a73bc9d30d55545ea8b91c2a86750cc49055179f1a42eaa74d4b529d224dca8b88851cee52d4a75951112460484a1091eb125a14449b6891d266a543aa10c92f299a24b4288928728424e92a8bce77296a248c090891d126e545c842551988fe45c2a8bc923125a14449b693350d66247aa8ac7fd10023eba808cb5320222d4273bd4b529d624dc73b8885119248e4a8a837912595456044809512460484a6f892b125a0e94288936d230a4aa48ee8ebf212624e48a59273077a42eaa89c91d044a480c064929521624d72942c921109244eca35868b272948e691c8379125948e646489230242537c4958063019a24b4288936d024248e448f869b015202cc139827f29ca4a8ea7c90f69cef52d473b8379125939de49b94b512460484a6f892b125e208c4169511123a39dc04a809101122464311892d074a14449b69185250e4774195832f127224a493992a3101a542c9ae90a5123e09cc99a9294aa13327416e8c9a9cef24dc491812129be24ac031892f104620dc416891d019a031c8588e35125a0e94288810b26da4dbc8c292871cee542474681ef06560cbc19488cf12524a1449d880d2a164d7406d90a5123e09fc94a5509aa12248aa88c92302422474857936f0a2224b2a87c6b3123d5436289893ca9ff3fe4a6694feaa171acc48e5509923a520c359891ea9a3534449b5507a01a24daa82d31d1a263f449378c9119ba540e6528cbea003168c8005501a5b2148c81a54ff8bca4532a7ec91d13964d72a7dceed1e0a3eb2a7cd14d12f6042aa7bd17d12ba4d6aa7ad0c724064dcaa79c6170c523ebc89d87fd23f953c68eb9386a9df44ec8fe54ed86fa24a2a75c6cd123953a61bc892ca9c724dc4978823266a09fc13e91e5299a538aa73c37d018d53961cc83ad1f514a5679d9294a9c7018c497914d105a1764a4454e186f24d52a6fc833125d52d649194b529be07a49bb812d1259537e49a86cd1239532e3bc94caa9bb33441818ccea9b74ce406654d99546168c552549797de525aa60c5bd2981535e48e86cd126952d649a8923296a09f435b891ea9ab39a47668fa8a9a724743608934a96b24dca5a94cd126a24e443b909b1242534645a91e4a99f0e4c7d454cda1e21efc48d94cb925a53261d2892aa98f017499f54b3a0223f2c86c5497a6464c747e8540b9fa6331467093191f9e330466e940aa96b52d4a4b8923296607a49bb54c58c562462a61c92d065647c2a60d0eb0b6a52fe7e18faaa92f24d449b8877292d52c62a1893ca92f248ca4b94b1125d52f60d293bca5933f1c96454b1926e20d4a58891f0d6e24d2a5dc03521c6031aa5cc05700b624eaa5bc937116a4212a5ac91d0d9a24d2a59c12d125952c649b9335210952be05b8fa8a93342e47938faea95743ac8b3539791124e5aa54d2731271525e49a8923126e525c09794a903d24dbc9bb8997127249cc4978877213652aca4c523f8b4a48fc7d4549d8c865272a4fd3d92092414c5a4949ea95b009c0648e3b202d52ae49c8937124222d449b91e5210a461c2e6882d29115246a488936a95324d4366891ca94f334417f8ccea94b3fe40319390a94716442cd8faa9e4f248493e8f271f5552564958fdf292a26648c14f278d2a4ecaa4dc51f2351522649c90f727523d04a1554979246)) (q (ReplayFast.packedGroup 6 0x547649c888b0fa222d485d4eff83aa3bfc0e55473a8e6248aa05c92d077246128afd17726a9560eac1915f28155036ac1915f28194f4e8af958327a55196a32951d293d4bbe8af92eea4db457c9365005a2be4012979d51d28ca4bca96fd4652a3a4b7a974d4652a3a4ba2971d4652a3a4b8a826d04d200d4c268269308a22741348894fedaa3a3fb29ebd51d27ad4806a8e9200a46354749184fe9aa3a3fa2820d51d2081413ea32904ea5b7547496d4fe79fce41529ecd51d27b14bc6a32951d25e14c068af9300a0775194a8e903aa21f5194a8e910ea5db457c97652e7ab064b9a88ad46522294c0eac19302a61f560c9875269ab0649a29e8d15f27a14c4e8af93129fc3457c7f0531fa8ca547498f5105aa3a519488252e5aa3a519497255bba8ca2d22adcd46516953fde7fb8b64ab6f0e9494495b29dff3bfc7438facab6b3b04768914aab670ea41d3938eab6307a448e54c98efe1de4a649354ab5f11a4849889d23fd56b641a958503954ab69568469126942c68588037123951567809454a9df24bc41a94eea21b24dc496850f221956ae0e581d31c863a3c49d55a98e061bd49bc55a5923649f49cf5587865645dc7c854d7a9ae24daa42d4851235568649b887729a13bd67828ef4a103187c84054e39ff215c40e554078332501a80accd10eba333aacbc14302963eb2821d579245d3a067408fac9feb1edc7f8c8bb23d53cf60fe8f3d124141367fb904d16d62da47f88b51130a2d4a7f3d51d1fce2bc45778ff5208555e6673952919d1457e69d92a51a79560e4978db32b0a36c27fbcff728cb2cfc8928b40aa3b2894a8e892928ca24742a98a22aa3b289401c8a229fe32d8c7f85043a7b2410aa3bd4772a3a24a2a4cd4991241535e22f90e6aadb55b4a6b81e90d962472a6bd4d72ada24bcac282632b06457c49b845f2af224d2a6bd4d70a1e24b2a69d39b12ae405aa6bd4d7126d54d6a3a95351241510e89d90a4a9af55b449788331256098c031900b29ae24d4288892ca9af1b5c48e556d925e5614ab6826329ae510c0f4956926de24dc1da90e708be1b2449a5443a88655b446d892f2b0a535c13183b521ce117c49a86cd1239510e48e94d7012624bcab68263126e20cca6688cf1256018ca7c810b2886079c0f794d32b2e24d2a69c093299a20cc4958063229a178c085892d29fe0de406680c72a5e461473a8e69216238d41948ed31d8224ec7d48e4d08ce4d4c96682cd059644949025597925e535c49b956d04c6024c419892b11aa565ca699015123e09cca715443906624ac031882d2b0a098c96582bb039e054ca5482412885535ea6b89370a1e24b2a63c54d2409535e4978263106624ac49680630a22402ca6b4e97816202b499c8eb11d2d55b6ab681e9298e2474359891ea98f531c49795a12ada5614ac395a4ab4f267c9b855a584c6567c99a936d03d21b1448e5597923a1b4c49a5587ab0e117c49b8263298e568499a956d03d22474362936cab2707dcac95239926e41fc1d891d0ab0f55b40f495871239568e3949204ab4355b40f4891d0d96568279fcf3f26b9515e5519457154956864979585298e5684ad1915d1259568eab681e9123a531c13195a30d8a4db2ad1d5a3125e20cc4958063012655b40f48263054a52a413992390762565a91cc9350126098c91c91e4ab4755b40f486cd12395686ab681e92b42479c49a55a18d9a2472acfc93720fe4da2acec56b26bd566e64382c719114afe95f89209e7f3cfca224e41a29a39049ad559986fa4e92acbc69d2545565649b83b121cd564e0549170ab23475c9dc54c7aada07a4a63558fa5b2147481a54c7923a531cac786d71269563e288892ca7b724ac7d494e505f64d5a820d0411e1a4f6aac6ce6922e1562e48c958985824d32ac3c6cd12693c969b08f252409531eab682af04c6531c286952aa98f55b40f4891d0d9a24d2ab6c2632ada531c49795852b0624dcac3845f22bd561eab694c704c655e449a515f926e457c873558384c6560c9b75585889620dc49b558384c655a4368891cab0324b419583a526a955fe71b893aaafb4514490557b926e117c8ae55798daa4dbaa63c263125e531cab489370a1e24b2abbc855113e47eaa15d42b12714af642491faa98f531c49a8511125955ae56b85bf15a9531eab686d712393cb69d48f2d27293cbe7958f2f21ed55d6a22851f1f55544ea898920aae724d4968836922d5544e85c9394aad3051c965556daada55a404982632a2655ccaba893529ce117c49494c7089624bc41a956aa98f024c13181470896072c10b94c70d621b1435386a31232247ca168037257955d63649568aae7544c287892caae33fe49ab4ef39de64062a89c9372ada098c0a392cb125d55ae41c956aa9db2034a769512aadf068c9c3556d923a1b14ab4556ba1ce0ec44954f3ba952208c79d54a9a38a52a2ab4c26326de54ac287892caacf0b0c4945563a58624aaa5ac47d203154aea958923296a558c096892ca9d7107ca755565888606940e75563924607a4910892ca917107c20c948b2abd55860a68e76aabf107c20c907caa57248ca95812d125955764e486aaaab74a3c83e533f80be4cfaaacc91b0ad616649b25557a59e41ca7fecffd123d555636f86aaa873105ca1c54e9923615b4a7455539b7a420c6dd4f3ba66a) (q (ReplayFast.packedGroup 6 0x278c9d050f1a1e2533448d54139d7e504ab5fcfcb29395af67fc90f101fa4d92b5dd07b03a9423e878908f074e4d92b50d58510725a8449556b9a7763c248b356b7a4463b5c9dd56b5a44e3eb277bcef727355ace4af81d4ad6305f489c504daa9a41347f393d7209257ec5b08ff7172a499c5f1903724c6446c5bb8b91261a2f845fc926b21aa444464a8b5b16e62e3482c8bdf17ea4bac8839117192632bc9e48fe9208e4454932927117e24c8c98e8fd1192232ac66492e12c0a3ea498f94a726425034ac196af996e553c65a56ad90b25aae8a28f6323855aa64068928ad4f24dc48589212d2e1734806547da8fa247ab4bd69712415a661cc83ad2d3150c67a586790cfa24740319430ad4b24847be88b92a255656ac288352b295a8eb518936ad435a8449b56a388925a861d190e6ad3f39e438794a926d95a7649c969ba516247a941c92111764a0ab4cd1d71f52248406c9697916a1bd487b5695926a0d8c9fd5693a31a459ab48c4e712715a3e4908fbf29155a362119398abbb0284aee568b9e9619f49b752d1a5a20da495451f3806a47cc4945689ac46470a86fd07f0966500c87b5687ad0e027c046933921be0322a01c4a90966500ab43c0c7019e02a486f51f3a16200ac8f99204ad0b00acb41d1f325895a069bb8221202d55062819540a2bb24dc287915ca64f572c94d4ebb819e3aecb0b5585ab0a24ba871c50f125947068e090e2a4d349a46df530fa61e4c9a7fbcff716f956e67fb8b7a9fcf3f9cadc500195462a94a969001123d59fe10181f30d555336a6683b5126d39e6092891b0bf604bc491543d93ba50f2b3ad675125953cea79892ea047397c811527fa4fe24baaf9c5492be555de4549576aac3051cab0546d8df251b2925d24b1239509ea13891c9ce339c473c4feb9fd624baa82c02b2a0958deb1b8938ac9f593c48d567d8a0e43427facff5126d55ee288957aa8b30174a2c5197ab0a465a966c8352599573e31295ceac77027cb1d54d3a9a62472a7bd4f7123550068929400a847508c4975501aa022462b3dc4af09bd59e691d9222acef11fc7d45675872a47447689184a4ff278c93f56738ef64d2ab38c47d1f5959be48c856d240959b69a589e3253559ae34586aaa86f20bca1b566990664e3ab33c8b521ed59961149372ac6b32fc6609635196d598e1ca839f2671598649a8477232645d28e2c6f5238954168588035225a24a2945c93506f24a2ab08c8330ef242caaddc4772cad414e9ec904920a656ec48f8c012a5a4bac7f69107208e445c827961119262e34654905919862f7c6708bef26324c8ca8295daacbf24dc419890923d5597649a85112c39596e36286b32bdd3d769a18f5d1f215966359891eacaf21dc44292a8ac6f0a2cb1b5655923216642a6912ca7134e244c99384aca7108c1ba93a4aca31b1449155cf907a1c8cae7564f8b3259362b69364ac97052448c5257aa9a495c4954f879f0e3e1490250a7923a051c8535649a29e3b9c0e55647a9720742b22c0c32271590e44284c3231a4212b20c6f51271582eb05956ca38b24e48e2906cac7f0dd4494563d80be074275dc0c71d76033aafcc91f03e657e2b1dc37308ce4d4aa23d447123d58e6ae09626ac6f11dc8395629ac52246ab1accb52a9e3f3ab19c3c512755636737958cac63344caed562f81b23ffa780cf011e064f02b16d0672bb6344cb15d26f20ca55e466b4ff1926e1ecc7f85629a6b225e48a65627925a4d3c4d69354ac4b2624334562387860ef4a0c8fbd1f51588649088b52729587e7689166a01f403c494561d926a0de49d250b392561c94859561b925e4a6cb0cd4cb200d585e7348fa8a95b52b448e561586ee4d52b09cf8f1f2647eab08cb7316ea2da4a2e9114a85724e4486942aa91352244868938ac1f07a49b7515f925a457c497560da162032275cd3a51d724dc2b05c835125d58268b09338ac0f221443b9370a5db4f3c66f93191a2a336c9378d1325da335c98b8d1125de4b9c6bd8d7d1ae2440c7f0560595ae2b54a9d90eb1241580e6bb9601a61e3702affc9191c8e003c81f55fd954602ac55255fba0a656eaafcd33922e157de614823f184d38fe71f893aabeb0b4448c55c7a9ba54440b68facabc72e143278b82abb7345497693132bb557aeaf58c9cabcb579449695e321be571aaf2d5e5125957ce49690b10a9a24a41bb95f1a8e2031aaf7c91f025a46faaf6c835125d57ae39e8c9aabd31a2c7f255e7a9521c349bc55e587260ee481955e3925a3ea486f839d26a9578693e8920abbf47540fa9018a8ef274caeb554daa9a51dc48c55dd811e3ea2aedcd7b260557665a9949d16a14a8601592a0abaf18ac2cc86aaabab095cae44f2392421a3479690f70cba3c8c355546397aa2f5ca31868f1241574e8f1935726a23fe4902872d1231574623e9370a503545c94091c29e77278479d55cf900a22049bf55cd993a1cec64d504586ea411286cd0d916a1572e22493f7125d572613982baa2fb017448c86232859570eae1917cab8f0efc71e55c587461124a6b55c38742475a956d2ad08be4e3aae0d177125d56fe49c86f9123d56f637986f5123e11dc49c52198882486277ace831de945de8bb892ca0ab00b48ec520b92561de4905933d1ee61c847d550078efe4d52894c93722524472a4fc679125d) (ReplayFast.packedGroup 6 0x3f44bb3d31d2636309c98594752ecb49949385031a18e4a6a822d04512693f3649a83752d89566e49b88bb0f664dea95ec9392a26224495e5463ae3224a2a9ccfd3198a58d466d962b19ae5d4c98b93132ebe35ec7f08d77261f371c9875257a4ae54e2b97d2572e5d5c3eb8794632b36495c7e65635a4ae58d2afdd59b2bf54136b87959b28c64132aedd70f2bb54bb6b8792ecab07495cb879582a7a75c3c9e95465ab365192979d25728c6566c97952dfa8c6566c92b92dea5d3518cacd92e8a5c7566c9715061ae1e418296dd59b25b5411eacd9046a5eb495c97a52f1a4ae518cacd92f09f9f495c7e75301ae1e4c0281dd4632b3640ea7e9d2571fa5443ea31959b221d4f46b8793d0a63f566ca31931ea20b518cacd9104a237495c88d52e5ab36518c9725271a8c649c2889d11328c640c281bd463222640dabb1d46317bd5d8692b8c90aebf5c3c6884ff79fee2e527f3cfe716c15d767fb8b96aeb7518c5f05759a8c62f8ababd25719255d5692b8c94aea75c3c6895751ae1e3452ba7cfe716bd5d366e39478ae97330c652973b99c25ceaa81d5cd2a05569ead392a8ae532b5ca299728ab87570c8a6574982924e62ba3d5bd2e8b41ec49057439dc63b6c7a592cf26955bde49c8701112a5332948c08d25215036b878caf1956332466f93191f76576ca068d132d5e5bdaba0c14720f95cfe23b9018a34320c48d050d9a1b22d4ab9ecca52e7732fcb16d70f2c595ce603181cead4320d4b5055b9ab8243c49aa56319fce566ca3192572e1e2d7c5bb8b91261a2f845f992eb27ae4124afd8b5b16e62e3482c8bdf17de4c8c97c9117192624846149453263a3fb47e89047192244546559265198649c4670930b1f764c847e98cbf2c5b3374b165309923615c49c851f79fce444c7fb946324ae5c3c5ca926717c62fdc81b910922362dac5b08b7717224c345f08bf325fa43548888c95279a413c5b98b8d20b22f7c5f792ff220e445c6498caf198e24748fb931d1fa232446558cc319c23eec9848ca52af232fcb1851f7a8c647da7ffc1670c6e2472736cfe91fda40d456b8ad52c0a39b47ff891aa6133f9c7fb91132e1e495ca319031172a499c5f18bf72212446c9e58b6b16c22ddc5c8930d17c22fcc97e90d5222232546568cc725c224748278b73171a41645ef8bef25fe441c88b8c931952330c67093192bb6344c9378cdd197e32946488fd1263a47de991905117fe49c4a2e911524c9444e7fb911323ee248498495e3173947de7fb947522253fde7f38ff716be47dc48f95b928ba2da28fbcfe71fee2d7cadc954da41e2daa92bd257125255348fb892aa2272e5488957378e564812b9ad399217a53aab99c8a5254a4aa2b98c329065a24ea7f3cfe72b372c6c73c8b18aa735c3ca318be7171a41745f08bf325d6441c88b8c93281a32447e8931d24ca4c8c82d9538a3ef47dcacd8918ae5f5c3c6578cc725c2518c5f3940d19be324498c8fd12bb64c74689932324de2fbc66d8bdf198641646548b8d193a2e145c18f9328d543e687c8facaccf24843809666ab3f2334acf52299ec648a2b2ac9190c465952b96c9210d0e49f487b572b9c8e004481f57298b862482b93ccaf198e332465a954f1951580e9898fe11af6580ab92cf4b21495c8e99293051c155c863db91eaae3f111c83d52b3925e244c959571d910218c4a87571b8e4a4e0ab8cc92f0ef220cc94d53f7925e561421f93f72535555eaab8938ae2f4d5c78581d0abeb1cb4afa563199b6335c83390652c615c5686394eeae2751e44975711926e1eec43f938eae1f3434ae08d0aabbf107c48f95df29d55c36a54933521755c2e134825529a22482b84ceb526720322b7ad6f5126d5c1e1c983b907e15ba699c96172dd15c16a59935c9f2b3e2c7ca935cae07247c99c9446a89b513449756dd92364d94b6e9140ae034e3c7cc91e4adff24dc8f289df21093b9677881cb1dca453ab7ec779200e24ac1d1892cadf7201c4048929006a2472b7ccf4b0cf24dbab7bcca524de331466d56f584d25a8ab79d0c711464e928bbd0f122ee589aa9fd53f124539860638e610191456e442915aade324d41be96c4addf123cb76c22501995ba62599166adcb117c49a96e512465ba4366891d1322583c287892cadd724bc8d2929b11d220c4a8956e9adca248c096892cadcf110425891d0a1c7438c9b756e588be1b2449a56e3924253049c356e1a16200acb6589190c5644b2b6fc91f21e6264c89c56d1925a0d94b6856d9925a048cb6c80ccadbb1ee493e56dba446459c77a961709f95b66496891b074e4d6cb0b9184adaf561441991d0ac2f3b4c7609616adab0cac9aa56d3888241f2b68c92d0a020efc8c2568d923a00c4b4656cf9d324612b66c3792541487601580c6a18343c41d283a71256430449b56bfad7e4872b65c59900562462779cef51de5414e28289389f9b30047f38b5f1fee2ddc5cb926717c62fdc93590d5261240c493191111f9a32549ec90492bf62d6c5b98b93261a2f845f992eb220e445c6498caf27923fb48239115223241645ef8bef26464c747e88c91195633249709052ad930dbc9a956c7925a40cc9aa836f23b95b1649a842322d55b0e01a80caad8324dc41a9084a8f324e481c942528f14f769ee8296a64f561499355c5ab8a24daa66c9392176))))) (q (q (q (ReplayFast.packedGroup 6 0x58e673c9638aa8355044914f799ef25a92912d5852449607e73c85fcb03b5614420581ba1e21f12bf8d7f112455eeebdd891ea6b34d6448d57e9afd2248abf7d7d32fdd436e86d8936ae3b20b4b8e55a7ab4e24d29c4d38912715bce8ad96f2a48b43c49225027a2b6409ab34c9370f7a59a2c0ccb85035a2e0aa84c929196e5424ba5560397de2dccb015817925e2034b8c58159abe588c6b05813a8264d3ab4cccc72e4e32dabb1c65b035a074a82dd05b2ec553de03194f72d32453298cd3192ea144468889754b00324d420c9800b02357049a7580fa4e25dec932580d843a4dcac05c0630396111c77f524ba6465fd2bc2ccbf2f095486a908918ae6b42f4b9a94eb249555e601a9142a96b247c8ea94b51f59534e8d894d2a46346349dc57cf971a5f3cbfa4f0daf3a4992900d2011e1a48c2bcdd79b2ea954660599518a72f24d43fc93969f77025499c52e1a5c23eecabc8cdeafbb24ac67497dcaa0750d4a8158099ff2467aa5dcea11d460254a5d549ba9362462a6cd4d91f562a8c2d28aa4b00f1ae44915603971a5de298bc92f22764672b15cfd32c6a331466e8cd72c564c5cba9975f2c055ffe37c97ff123d60163588922b0074234b35580188f64dcabffc47d02ca51b2bfec91f2cfe46babfdcf4323515fe6a468fbf28bd5fde9e69768afeb2484613977b2f134c74bc4579ba1aa4442be7d7cf26453f467e889352f36144449657a99fda5ea2bf9cdc920795fc64e693acaf37248c362979aafdf463425f9084a8df4d4ca374fd18d9a5e6abe9d7d3125d445e10f9372a6b34d6c4ad9358a0b341ec7d684b7244541267fb92672eb25d3c9ec90492bf62d6c5bc8b91261a5d6c5fc8abd2402411c88a8b75171a4164bb18bf525fa4354888975524ca49c45f892ff220e445cbab940d2ec23f4498e9323221e54b45ff51f799ce3b248fb5589805a5622763cec71da64d6aac9d593123d5fb6975977eae5355acb9457eb916a239abf4c9c727595f9e4958ce92a225032b5fcb532d7e2d42bf2ccd1199e537418282f924b15f8e7a593acafc31fec85257dfa09257ea9c0d38113764d12beed4a728195e7ea80979ea843200ca1057dbaa024412becd3ad2faf47248b34f3d9e7a477cb1057d59cf24eb28fbcccf28193b0e9ec90492bf62af405b8ec3154a326c8fb5053860e494abcdc92f2fa65e6abbbd77722295f4e48b89352fa624dc4849052afa7245c49a850b12595f465c697cfaef22fbabe6c6c91245540eb1695031f555f2eae68ca4af931b24491523f95462a9405b923eaf8f01749b057c5896249cabcdd79b2f8a248c287892caf8b5e6c496850b0d9224d29b0c91d029200acba48ee5202d5d2648e802b2e9159969379665019549be48e9121130643b2bcdd79b024624b2aedc447088647529f7d59723aa405a7b7cad71fd958a648e91212732052c8ea556984da55a2b5dc419083e565cb5d579b938a5e6c49a86c91246099ca95579baf361444496579b8d4e2f9c88986a50d321a7c80189c5123a539c65a89291c0e24dc983892f157a2dac4918c5f0d921ac46f9891f180254b4a2e93d72e9e2ddcbae892d1ae614141bc96cd2b6e371c49c80c725622464a3c90b115e216542d09049286a57ec5ad8b731726417cbac8bf724d64bec88d979b106620d4411892b19d22e74031930d2c524d64bad8921184e5a5c5f994d1116a1bd486a8f6f0b824bac88887c51f56441cbaa87c92b9a445c9e68cad27de5d5c6638ca925c2330c67093192bb65d4c9378cdb19a240b43e7884d23855e6e48c85a10b2a50d457889c5123e54b449b8abd200642149c7979b2a1e3db445888b51256339c7d5892118521c943bc95cd28a60974a3a951b29fe5c3c9b08b9d1e8619e433457c383ca057c0cd932aaf3724dc801908500c622d4bcd57c19ece2412bdfc12112455ef60ff9018af77447c4c79138a7eb11fc9fa57b9923a009c0b19120af6f472437a917104022482bdac8951f555ece01380b1019d5c6e49585952e3548fe5518aa529b257f491f57a9a08e5ea2bd8c1f72dbd5ebe496839728155eb683d93baaf5749649cd57a7af4e4c82bd4d321222a5e9ebb2930aaf4b57ec824904b15e25e8ea9d8fecad074874b4180c6af4349bcba9579f9fd25e768239114af3758a449050ef859643bab3cd6791241414e829892caf3322e48c35545aa8a5e1abcbc8b323c95636769958d1f513aae9b88eab22d55d36ba6892ea1b7436c4db91d0af1733a44958ee329ba5234bc5579590b2480abc9c4432f23111c9ff578f970a06845c157179256110cb8b5789a4ca3f449389761261632ac9909788a92f525cbb0559188e611d483d9590af1b51d4932578ba81a40f2bc4ccc92f0f3f4c66296352f0b3384bc2572bae562462bc2cfbb2c595ca656a973b2e5252fabc1cfc71f595e0698b975eaeff441cbbed1172ead5dee5c2946b17055cf64948cb524aa5cf2b03c877126a11dcb03573b95ae58bc56a573d99865cf2971d2e324ad560eac18fd32d5e3314b9d5779a0b25d8abb6d1171fa25d5cbb657779fda411abbac937121622d4b7f55b3926e43c4ad989e726f547de7f6904723ed5dce23b916a9ce303547385771a63a5dbe7e89760aedb5d84a065123a66a09d4891576bae522b52bb4d11920b25d8c5f7932325f2445cbab940d2ec2) (ReplayFast.packedGroup 6 0x456cb799657274a561c849841f2c1a4c1c10f94f0a89324a4419892b2b0a018cc2086c92afa400c049809501222464c248ebb0d62247cb41914b125a0de48c28ecf230657d4bd789391da20ef49aa8fc50d8a208c48993371cea431c3fd961d24564a9c7749093260e2484b3f94f09ceb24e41bc88331256208cac289291d765c7448993812b0e58347b3930712424b0473a9523130651227b3cf671f264d647d54e719e964b2cab29596a6b34a9c7d786910d554e069c089289dab55f4c2086c912523aec358891f2d06452c362892d06f20254c2488331256018cac291d701ba035476a892123064d5cafa8329065a46c473a90c710aa48acbb99093228939d6196832906f2561c962960d24de494c20c841f03ca501cb9c5849906624ac1d2892c9d771b1448e568386d202cc23f80c922d639be0c28181259555f6494957d0d8a2472abed8412afa39bc031892b125a1de41bc96f32d0539beabe915b1cde3aecc2498410d92042c8a6892d06f25324b66961d25ce033406396f31232106420f81811cea4b14abf81d52bea3934a0396c92e62585c1f8557d9cde3aecc2086c9122655f4031805500ba01644958919125a1de4abf837926b24b9c0669355230a5a0c7388e691d8e3a64863893b2c3a48acb21845d08c61ac48e6891f12725bbc23e821f2eea501c911557d9cde3aecc2498410d92244c085914d125a0de4a6496cd25ce033406392b1123239d4019971d2afe496489281470296050c0c095610d5655ccb0e922b239a247cb21909312725bbc23e821f1f5a59e4ab2913b2af94966c208379039607549618443088e39349c7952f06525cc492c8e8f032a5d7ca759651273539bec2086c91cde456c968984506f224b2c22d4cb019a5bccb41892b29ca39a4c224e6f922656dc4964ebbb09261043649585259620cc416814b02860524495891900c65ce4c228e4d1d764534496859906f24b9c06680c71cea0604b0e922b22b6558448f96ef08fa087ca5a94071e1658beb9893569d77052c76683ad1d7606040ba957329ca475cb178e691cde2484880907127664ea434388b5308d6126c2086c93092456c49683792c3a06140635847adbe24e2c24d8410d926124c2383791259611ec238e410d62247a720c913018e06149d2964322d655ccc1f87fb0ffe487448c9007019a3d2c8ce81e503d65dccb77847d043e24e44228feb254e59e4c258e4124a65b3c9aa584ba562612c35556798d16248495f967908c641eac25c46508ce60dca785849922656dc4965847930607940f589132b0a20cc966892b036261147269847125a0de497380cd1cea5cc449d93571d3a0fc2c23d0f107620e641d68ebb030a05e4ab994e523ae39a4737892129a224e435896deb08b51ac4964f25925624a4952921d018e2464858957f0e4a45349a18ff923ea3c947d0cf8f1f41610e8c09006ab6348ec4904f9f9f3e47b2c20c9353082248c13395b0b0831b2449a583f9e96586a924d24926b156c694c86cd2b6160f687884cd271d40967748eb120493e867d092a6af575eac48e583ba552504c8c25839925e242498b583788be24dc45a9086b06b24dc48494b6b0674e949aa90c73041555e49788352c86555c8ce4ee582f63b92c18d41326d560be48996c0b05b0e94495891310664972c15d3a51dde4aa282fc935125a0d8c8b58ebf2309594eb298934ac7f2034b1f905ea8c7431c2119462b05324b49aa91852b8247747f58938a65f4cbc49454f1924211f423f907b29e15c8eb0097229de717547795827a5b65da2bfbd1112fed609681e9069a7aa48d2ba6d74d20d15c4eb899068a8f351e48345235a46a41a281cd03920d1608eb118e3cb04357049595307916a1bd485d546b874a018c085557f92561ef485957ad92424724bff97aca707588c8c24f259e4a4e0a74ad39b27323a54abf5783af0651aa81dd2df2076330466e9042a0d341a4be99306ad4b2e44bae4eb796b63f9a763cec72c2e3adc7d455fb91724deaba5cca92e95410e7f19042aa6354c449557bf83ee59dab3dc4412cf55be6b7c86792f7d5656aca883912554b469688934a95f4b6cbd38fd2abfb2a8c55295fd295d5d6eac2883521cd3b5e76b91d0aeb3129c2549702aeaf5014a019702af63247c05497b0ac6b3f4cb1a575582f2447aba9d3d927ae2b5c56a80e328ad43665b4891d171a4464c0c90d92f395d468c69386aec333441868cceaebf07a4baf505fa18e20249d2575f82420aeaac8d59112414b9e01380c6a4db4b7c66e8fe320ce410e83293031af64bbcbc0904320c53a06490847f08fa475cb5c8e8127755626ac489189d6f3adc0665061a0c249b2802d06120094c0698092e6a6074c0498153d1a7a24c0a831d0632ebd3fde7fb905eaebb5d7482f52679fee499a88ad75d24cd3f9e7f38b78a09f3f9c5bb574fae9e2dda823d047209d4b6e96d9114a62b4c54bb05067a0ce5d42832d0652ea53f5e7eb97549fab3f54bab505fa0be5d62933d2672eb1417682e975aa61b4c34bad504ba09657ea779c91b2c5e4d6abc5cedb2f155ba6b748920adb35b6448d5059a0b22482a1ed43d125d5edebdb891eaceb59d449b4f3b905a3cea811d5c12045493673c924caec73d2cbb15773aee624d2ad9c3a72b655cce8ad9732ae1b09f4b864ed99db23bcab73d6e7126d)) (q (ReplayFast.packedGroup 6 0x1064863883319d224ac88980950112400c65a86c91be62af4489891f180254b4a2e96832ea602c4056933924d639b4ba7973b294e4bec8258b9116b64c345b98bf3171a4bacbbc92f717de4bd499192f91fae4f34a72973311ae56ec84982251c0e24e4738975f2e9a44ec62f950125b624b4a508d732ed15396c20841f106624aca728419218e018cac29619297a42947a592cb2e72565ca0381a927b65cc449654bdb0822464b8e97af127244ec4288fbf0c3a53ac35582fb0d1646144908ed1297955ceab986b1123d55ceab18929254a5864b4790030126024448c971d1046610475d86c9274a456cab9916b212620cc49580632b0a0224b41977308fa452ca72893929f239c2ab9c9190e921d343fd8faf254e1aac7a29276a9f33aec95294f9006e532cb064e71906624ac0318913228a248473890a4a9f3246489d861d0d563d148c292771d9e1cb48c1568f9252558c95286c930825a3c863880d0ffe1fec48e94f92de655cc358891eaae74a9448e916b2126244c9d2983d2c86487448c9573019a5dcc114847d044a087c7208939273644940a395971f963ebcb3c86ab309653dc8a68ff9036e5c6c9118f5b260d5a3e36286b1122624744949563254a610490e89192e3a53e4a2480c721620334364891f015202ccb4792a9274a11dc0c08939275e44ec7df94eb307e24ac3928f5d1e4a4824496583f80c6110c0e5568faac64a94c20891d019a02b44898929243a2464b8e94f92892031c01990b125ce1b248ad983d2d1e06049d7983f00c6042c92c892cad1f244cb21891d28924a94066916b2ee6424c1148225043e11f449c939b2b2e4494b47914524e62482b47c47d254a033410f822522b6244cc1e9643016624a490e89192e3a031c858913b2cf2612ca7b983f92563c943928f5ca9f353e4358891ea9f31b24ab192a5018e39bc8b59093106624ac0319573274a561401980cd2ee602a449c94e5021653e474b89212d2e1a2cabed13b22893a5e495806301be3a5c0f281972e71612649695b72c4d558ec2095630d925384362891ca9c30df4b788423006a0324a65c6c50d6249bc114891eaac7610449495632b82532ca70892caac76104ab183791259558eab19849119643c48ad98412afa3aec04a80890d92244c9d296570832107c849983f125a5ebc75c91853076248476983bd20f642ec8e493b8b07f452c75f9184b0936104c24837912596126ab1915b30926104494957d0122246475d971d012a1b2448993a52de6595cc1f968f2d093ae649697af072e24e48c283bd260d5a3e48996f3275e107c20c965722b61ac448f892d2b760e5c49c913b1f7e53acb3d91eb201a463449094f101be41ec10c93b8ad0b4ebc04a914b1cc211d4b428181127224ac961913b201a5a3aab1d849308224a4abe809112323aecb8e8cb50d922af448995631d72431c40687fb1cea610c1bc892cb08702440498be7012a022480186b1305345ac84990f116d63a94b9d93d9222624645ce891f180254b4a2e97731cda5d3c49c904b222a2d6c5fb8b7324d62e4c97d930d17e64bac97b92f5125a4d548c28e991da60ef41dd9307124230a4a3a9107171a3f5cbbc93cd17de4c8c98e8fd5305246ac7fc806300aa016449591b124de009c8f9893b224a07949cd5829b08245ac849977312724e94b21892d21e246141de9307124252847528df30bc260a4c0595d51c0e317cbb79842b05324847a581e930524eb430e91c92cfe4afa73ac091123202544898ed506f224b276ac8e7271e400c9d2916b08b63b54358891e9dab4634bb98939116a22c449094f1254e59fa75cd8411d720de449654499e964a6a75cceb921e255f4048891927020254ab18ea52e764f64c2489291d765c740498be70112400c65a86c9157a244cc2086c50d622dac48f8c012a5a5174736904b16b62dcc49691852f5e52847698ed11272512420c841f275e3e3c422913b254e1aac345892120f659fc9c35449af5e24e449690f1230a3b441de8d73173a2daca2e974f222a2fdc889926b25f62e4c9868bf325d64bdc97a952d307e61046f9916b21264c1c4908c29301651d4aea91071c0e2e3462f8fd72ef25df49e68bef2e4e4c8c98e976f30862bc4b18974cb08735cc3de97dd2e993ae6abe9563309224a475d86c91226610475c837912593ae604a9003307e4e3c1cd88e7231a6104358891f230a5ebc7698939116a2484c058419083e41ec9dc898f270d602e49093a522d6132c22d847d20fa53c4892967eae8b4e948b597730996116c23e8939039e22d4ba25563aafa1b248a5956321e2602c863905eb0176104abe914b06d261244948ebb012a1b24489983f0d620da448f847f267245ac06484192d0a05f40c0892b301644e2ab1d8412afa452cc2489291d761b244899563218e3ae4c1e905eaac74e3c8a58369012a60fcab186b1123d558e1b4847f267245ac06496850302558ac24c92930826124c2198410d9224a4abe90030126022404a809112326124419892b00c6561475d8913125a0de4a2488d5119e1b143588ed5123e46acb4187b72a5e1eec8c2914b077a0ee47678ed1230657d473a90c710aa48ac849925ea8936104364957d125a0de44948095309220cc49580632b0a3aec48986b1123e5a0c8a59355230a5ebc1de8ecf1da224e48c195f52892) (q (ReplayFast.packedGroup 6 0x2e7448997ef271e4214bec9207018e0334494803701664674a1695c311da45362f093acafb3317c61492672e9e2e449868bf924d64354888903724c6446c490945327b2412c5ad8b73171a5de45fa92eb220e5df465793c91ae624b40498089012a2f9ca508bef26464c74bb78cab19925e1c990930b24e24994bce8af101ee1784bec50afa3924eb2a64d4c90d9224d2b49c6c5123a1b1c01a94cb2d853b564c793b8a99324b4a64861f0c56247448c81230d8e5b32a64c9130cf2532449685110a0a24e4c02891f13563f4476a883502461b1c362891d25422464b4980c7019a481c85880b3015224a4904919d285a5c7489d90af22995a4e49686c5123a1b244898679299214442828939300a247c091850b13563b5441a8089012a5a4c9d690c12ea222d4c1a950711021a6cb8a85e11efe1924a8986690de23fe4070935eaea3244c33c94c9125a1444b4993ad01262f9c8898089012a52842828dc70a16381c3648df328f224e4c02891f0d8a2474a2e8b6b2e9e1b1c09189ab254254b455e93d71802317c6b98fd11daa20d44908c2928a651d49318fed17225a9488d904b17ee2d6c9358b7321aa2e34888905d17e64bac883977d195e4f24ba8898f28de540496d926520b62fbc991931d2ede32ac664978726424c2c9728af10bc2177c07b91eb2c4a48c2ba8c9130cf224b4a648511300a247c36486c5123a02248609693275a142c76a88352ea25672860d0c1074a48248ad892b28c64fd2ba8c5e10bbe03dc8f596252ea15676a64892d0a22317c61486790a0a24e4c028c0101262f9c48f86c5123a51745b5974f124251d4b528bf724d64354888911324c6446c5c8952d0d8e2af49eb94531fda412c5ad8b73171a41745f992eb220e5df465793c92d26022404a94a1024626ac95089191b8e142c70386c91be651e46b98ed5106a2bc4bce926520b62fbc991931d2ede32ac66492e12f0e4c8498592e52a025c54bf7959d2d1e5422acec9210246475cab981b9270d5c5649c88350cf2244c8ad88812e2a44ec7f5931726e65704494909323e24e8ab49c09317ce444c044892d012a528436389130cf2532428885051272601448f812313561b1448e92a11232371c2858e070d9237cca3c945d16d65d3ca968abd27ae300462f8d731fa220d437a89211852514ca3a92631fda2e44b52911b20962fdc5ad926b16e643545c6911120ba2fcc97591072efa32bc9e4969328de540496d926520b62fbc991931d2ede32ac664978726424c2c9728af10ad619a47a191a926c624a401b960d0846086c9375693a992141449c86f52392048c33c8511300a3b5441a95192d265672a37c91d2cfe456c4409715262e4dcc494821d006a49baa2cc1231fa255cca2c946eaa33546448f559d8122246404a89212296475cb5b962503725672b49d82d01ea5a4aa64c6c5123a1b1c3648ed5106a19e4489892d2336048c95094c91232456cb21983d0c564d548c295c12062417c91591cd21265ba4801914b042a3ae476986ab124248ec9c396251ff215acab956e99272424c362891d0d8e4a8448c862b106a244cb2186b1123e3b5433c94e7019a5bbc494821f2e3a5ba4a7f86692c4a488c324957cadd3456c41a891323725fac22e96e8ad1f5c74c1c5573aae6452cae154c9ac32594ca648928aae70e5c06f935eac3340c4b0e4ed59daa466c4965179a2f2467276aced50d9224d276aced50d8a247276aced51252108c0e381bf006a1b149cc4ed59daa586412e86c725422464b8e892d124220d433c89130a0a467449c88b50dea21244229432ac33244c33c88351daa586481894e104e209748428921116a1ac449c891f0d925dca76ac123125953868ad88772749558eab186c51239558eab186c929c26102ab1c6b11226558c95289292c323b54863957330825a3c04889191d764ebc818867d2892107cb8e80952006247cc14914b2d063f1444197332b76424c49c913b1f7e1874a759075125655d401b960d0452089410f90171d723a02abac92912321c947ae9574a0eb018c22195652e72248483895bd0d165882c14c91f083e10640488919125211fc05980c9305241d48fa5683923e244cab192a51252586476a90c72ae66104b47809112323aec9d7841f2e3a025404990030d92452cb4192a908ee24e489d8fbf0c3a53ac355868b124259fc25e94f0ad07558c95289292c325a3c8a5891f12263b5486395733082024448c8ebb275e40c433e9449083e1064b8e80950126400cb21983d091a5a0c495957f0e4a47d406480b1015a46ac02a8059125a4614bd78ecf076e24e48d8893b10a2405ca03959703924ef28d5d84108324a948d58ee523ae4494acb89210d563f2cc0551f5a18e024448c9003125242c4c14934323ea3e84a165683b082107c20c809320064a9403198291dca4494acb86ab1f965594490980b8d163ebc7c68eb89dcb3b9480b5829817e05f40c08eff22713b5635898412ac64a9449496192d1e400c049809112323aec36493a50d8a456c8b595732e3a2f9c04a8089196a2af4489891f08fe3b54c14914a9dab5dcc49c8913274a590c8ad90031daa239c9c787fb116a5124c0555739d7655cc358968316d6060c0c492caad07558c95289292c325a3c0498be7173a024448c971d1d766104ab9841f2a6a499c5fb8e6f0192) (ReplayFast.packedGroup 6 0x3d0cc0d854326c61f249f593c4af27018cb8f979329eb4a140e852378ed21d9c3b6922d23523d0c9ca86f101c248da7f8d08522b6381c6f9974d127224ac6738ff1245a1de457894f5173a5d3c88a8abd27ae5e945ad8b7317264c345fc903724d64bec88d8bf325d64bdc88893cd12323dfca80977b1fd22e34bce977917de4c8c97c97672efa5dbcb938cab25c2330c67095032ad6147c88294452b0642c4c0a8095018d5166ba79115157a4f5cbd28b5b16e62e4c9868bf9206e49ac97d8c5f22362fcc97592f722224f3449c88b5210a220c440900d1c0e37ccba68d73233a60e49d688492a021784bbd8fe915e22e34bce977917de4c8c97c97672efa5dbc657972719564b846618ce128b233a49f98d612b065fd4a299104a7e735cc7988f693036540c9f9949b0c023c7cc0f5459a33a24e445a908522b6381c6f9974d1232518c7f893732a06424ca4d851f2176159c2b094451e62150c998550d82f653ac0d481d0ac6306040e85229927222d437a89130d161a3489d91452452470a88bd0c72b824a6aa5dd6172e624d3ac08d81121495a3648e81492d195c7e12e971eaea3357ca088d60ad9b606c9f387a2afb346149aa8e991cfa24ea8fcd1f912515c7e03181d52e3e072a825d4c9173a2484a3a9267206e514c9ec825d185224b436386c50d921ac48cd8abd123a2dac49a8df3123e3004091952d28ba498cab18fed2e9e1414285851120962e447038c5f16b64c34ba6911b16e62fe45c6926b2ef243545fa911125d6441cbbe8caf27925f648ad86a917ce2fbc991931d2ede5b3441988c9305a5d440ff82012976031c0668e6f222d52ee674892b126a35cc496809529425f74a06914b29ba53ac9fa56cda99224b48cd86c702465f648ad9209196a24a43548be70d42220c44086c9126a248412e95630a0a37cc2858e072e9a144462f89391fa21b1448e96cd12321ac448f945d2a5a30045b58abd28ea35cc5ce8913297619cc34196311abe3584c0a943507aa0f0c3ea87d3012a5b24063872d006e481493b950d28b158c661492672e9e2e449868bf924d64354888892128a64f647f6904b16b62dcc5c6977917ea4bac883977d195e2fbc991931d2ede32ac6648cc319c240dc931911b27924b84bc396312c5a4c845788cbf2616329493895eb24ca4b6ca8095211f5e540c4589720a4131b2449a86c5123a1b1c211803526e6570ea6580c8a97724b436489350d8e5324490825d0246558c2888c5f18521ac46008b9d28ea499c3628b6b123a247ca2e974f17224c345fc926b21aa444481b92632236514c9ec8abd2a5a3fb48258b5b16e62e34bbc8bf525d6441cbbe8caf27925f643548be717de4c8c98e976f1956332497086a1110622048ad85051be6142c703974d12723f44b668919233635cc48994bb240e031c0668929006e02a40599317285a570c90495010216541496d91d719d24994b6492710e5a4c2c93b93210a3e50d4ac154bb925a1b2449a86c72992248412e81232ac6144462f8c290d6230045ce947524ce1b145b5891d123e5174ba78b91261a2fe493590d52222514c9ec8abd2a5a3fb48258b5b16e62e34bbc8bf525d6441cbbe8caf2fb21aa45f38bef26464c74bb78cab199222048ad903724c6446c9e485051be6142c703974d12725b348cd8d731226022404a94a12f0e4c84985927124ca5e7496d8af12a0203ec89d8feb241a52ecae0981326e55f6649686c9126a1b1ca64892104ba048cab1851118be30a43588c01173a51d493386c516d6247448f945d2e9e2e449868bf924d64354888903724c6446ca2993d9157a54b47f6904b16b62dcc5c6977917ea4bac883977d195e4f242828df30a16381cba689392d9a24648cd8d73122656dcbec91250d4618c430e8be717de4c8c98e976f2f2220ccba892cb259a24ac4c78201048a51ac04a94a12fba452c99c847f2eaa0322bc8d13b123a248412e97ef210a22c4a5d8f4b215224a4a8d87791256018cab281cb2d765e42a5dc91d12420974c1c920d125200d4a5d80c9258249babecc92d122656dc36489350d8e5324490825d0246558c2888c5f18521ac46008b9d28ea1b145b5891d123e5174ba78b91261a514c9ec8abd2a5a3fb48258b5b16e62e34bbc8bf525d6441cbbe926717f249ac86a91110a0a37cc2858e072e9a24e47e896cd1232466cb3f9751271e4214bec88b11e96430490380c7019a53fc4948037006602cc8d4920523e65c74a16872d1256042cab291d72d765b24b1d8e970d565e4c7a2928f2b2d43066148c0124ce247ca2e974f17224c345fc926b21aa444481b926322362484a2993d9157a54b47f6904b16b62dcc5c6977917ea4bac883977d195e4f246b9892d0126022404a90c117ce52843de8bef15e24c8cbce9788aea32e74490947524ce40dc6148c0124c6446c65793c9125a048c48f893504ba5614419892b00c6430406380cd28d639bc01980b31d2e489c8eb96c90592435c83d89832e714306674892b125a048c600891f185224846b98093011202545f394a117de4c8c98e976f2fba50348a5933919a2333ca8c847f019244e417c8305051200cc8d857d98d8e5324490825d125a048cab18fd10d62247cb3f86c9126a14146f9850b1c0e5d3449c85110d8a2474b668919157a514ca968fed28ba30045b5919b28ea)))) (q (q (ReplayFast.packedGroup 6 0x248434796ea9cdf0324ada80c6a9e3106420f94f6a3af248423f91d729e153deacb907ca0275e7492b581b92520dac19582bd22854f9e10296deb03f3fac98b95c1283d4d263be93489e43068c0ea4f31926e142c22d90e6ad9b511c8d99670aeef5ddc932571f83d24342b09c63112315ca67f5913b1e964ebc86393fea42f24b41959216ae8f11f4ba35249901a4c9a8cdd19b125d3ae648e80352d8608a4876582781825eea862d19b125d492e87883b129a145f6acb93fea48f0174923917c9dab56f483954f1924211f4a78907b1da95606b0b80cc9e1b4c8c8288c0124e2483c78657279f7e44ea9acd71d26b13e7e4118f9f230d61261be96f1006a570a904ce790d9224d41be9208ab6f22d4942582d923a5eac49d819529d5558e7729398a8b3371c99254c9a4aa3f3a825c181018d466e496812323361b2449a519b925a466c8258d73125a53245ce89130d8e1b1436486b1157a24745b58df3123e3004a2e92a12e9e54b448c911527ae40dcbd28b5b16e62e4c9868bf924d64beca2c956304da09c4133825d12b62f9c7038c5f184e2fcc88d90d525d64444883977d195e4f24c169103239a5ebcadd928b0846106420f95b7309224a465a8dc7230a5c74b938e99077e54d4bfc92e122962e3406380cd29b65de4019818503023f047588bef26464c74bb78cab1986338475388b9116a22ec91a93d5207a58b465f8ca52b9a57ac7d592a723593a9eb7f922503a2460ca038e5124a560b6a6486c728b2558c1338c5f04e2381c4ad825d04da1b1448e92a112321ac4600891f0d9237cc5b5904b1ae624b45ce891312721bd445a982d230a3a9c84294d12eea461cac2882d12565604ba689292496449434b861d254e44eca8b87fb228a480c862916f1e96609a925c93925422464a96945d157a46b4925913b238645347e09418a49724648d6974f222a4f5cbd28b5b16e62e4c9868bf924d6309c86a9111206e4bec88d8be717e64bac883977d195e4f247bf868b2a025dec3558fe9171a4ac42d0977915e250d45f7979d24953a9ea2c892d209624e445a982d230a1bd4a6486c72ac60974358891f0d92244c8ad88830d36595c753969721263ae485d914b0fa2506493e9248a8b31b1c362891d25422464358891f0d92412c49694c91226142c288850512721bd445a982d28b220cc411882d12565ca489286a10d2e187495394d122763f24b099517228a3d8c7b48f8b218a3d2c43290a92e3e4e04b4b8f570f421764b6650c59ed224b49d690c50bc23cc4ae08f21269e607c8a685ff1f824f9cc0d5729a8b220cc495882d10465614496904b0a0a24e445a982d0dea14442858fd10d8e1b1448e92a112321ac448f89132e525344809868b245244ec7d78fc11eae45148e18f8b2c2645349a795c106564e028a6c3bd078650c68a594daa0271ac448f86c712261aac1369013012650c48a694f6ae5351644198ce9125620b44119585125a412c2828939116a60b437a94c9173a1ac448f86c5123a51745b5974f222a1b1c55e952d27ae5e945ad8b7317264c345fc9037180249ac97d851118be446c2858e070d9237ccba68fd1254235cc489915b11061aa49048be7125232d45f992eb25ee44449e6972922763ebc8a2920323863f243fd95eb26e632b420f8cc72a6a4b845c6977917de4c8c97c977d1952330c67093191cde57041ed90c51abe3d2c9e8962d1af632fc9898ca52f425dbc66d931d29ba309cacb825d2abd39be419892b00c65614496934f233e588ca0c95f51d66031c8588e6f24ee09747975729a992456c9048cb5173a1ac448f86c5123a51745b5974f222a412c3638abd2a5a4f5cbd28b5b16e62e4c9868bf9206e300493592fb125a144462f911b0d522f9c5f992eb25ee44449e6869b110651642828939116a1bd42858e070d9237ccba68d7312265ca49b992031e3e21649d65729a54254047df88331256018c674882d2b0a22d455e841f29d65374b948095018e39bc0c2818104ba609a78fd4c922b64824494869b28b220cc4958063105a5614825892d0a0a24e445a86f51fa21b1c362891d25421ac448f8913212611f423f90bb1e623c7c12e95731306052c83a95969e3f5a5c9ca85cf1e323d0c8d48f1f278a607c9f285feaae70974ab981cd0b9e069c3785459925a412c2828939116a60b437a851118be142c7e886c70d62247ca9686c5123a4a84a2e8c0116d61b246b994c9173a244c806908522b6220444186a10d5248245f38929196a51647a58ff1246e44ec8a2920323864dcc7b18f69218e10647d593af2b824d3cb118095018e4d4c85881812bea5c7c7979276a46f5324489892d1ae6412c36386c90d8a2dac3588c01123e2474a2e92a12a5a3f4428585050a22317c49c86f5116a421444088830d421aa45f3915b241224a465a8ff100c62e74a2c86831e965d3c88a8abd27ae5e945ad8b7317264c345fc903724d64bec88d8bf325d64bdc88893cd0d364034c168e071be65d347df9501246e33a4bc993730832107ca75844329ba5ca404a80c703025c7cc13d41503a15ca65ce974f222a4f5cbd28b5b16e62e4c9868bf924d62fcc97592f722225ca4c0a9826af27412c4968505127222d437a8fd112322474a6489132126124423e920321763da4bc9814b2b2e41d412e9697272a17647998f191e92) (ReplayFast.packedGroup 6 0x69ca61885522763d0c79a925112324df48d49363291e24a401b832b0586450a928c05f24a1530e49786f5116a24b4b5591c31f56588c7de934f2986570449490a50ff620347d7891d1e863cd484491a89f3b117c49b983722b6466c48d9491125e20b42e687bb21e21bd445a892d06f239e4107846708ca5a5c9d48f411f3a485489d8faf27ca1414c0853e5925e54ccadc97e11251485632c8f4b2b0a20b433e9071242a2472c08d281228a588c7c59810a0eb04ac08e893aabf724dc41495faa0230de41dc83dd29b55766aec9011123e517448e557f925a0de48db9338aac70f14a5c55af925a39e41bc952e9ce724b487883792a5e4a1cbea51edab8247b2be0c92d1cf217dc1bc9581ab0246127adcf5b27023d84be05633923a108c85351bb925246ec9c04ed5a3923b52c1bc45f126e242cc1b4ed99e0a3b647d64f5f924249f47d588bb27513d6e7ad8f5f1209397649b8e79125e4accadc91b8a77f4efc7d45573925e3b04495893721e224b4ab986bb123e5b7c1488e352e6254bc9b58e5d2c6555ce8788033004e55cc73997d89d8324dc8cd891b122659a274cccc319c155ce49c892d220635cc7038df3246a4f545a889372336246c57796c5125e371c65a867d122643f49e68b6b2cd2009c015892b19d2519c81a9511209240f29e0c9a32e623a0e1e49184a44343c43de9185125a488449555e5925a38f41e495e4ad3332bcb4c548592421bd449089372336246c4859491116a4eb42e693a8ae7f5cfc48f55e5ae6224ec1e28e3ca4430f24b984f3d92721bd445a8f3d2c42085c8f387bb245155a648e8835028e561483e81d3105a41c4419892b013e0234ab492212a8e24e437a869d2c41551e1bc91dd0a0a551caf25569811a027c8018833125620d448e81472b5a017c48c805b00ae3fe4ac281d32ad2246c73c80c5023a5af494b9195202e233ca4285bb1d063f0c7d692911dfa0bec9e091dd076e0ef48d896f7123d4a2612d97409e3f0de404c8919125e152c049891b2c1a42d4ae08f1f21e2268c94490b29e3f0de404c89190a96583485a95c10a9a3d2ca56809312363c7cab98923216224bc48e93990832107c046809f230a3a648ee8e7b1d824a4476883bd2b5e558c49596d72afd56be49c891304de096c49086f5116a4c1c8e195af10b24212ab1c91d2ac652e44af940703a555ce1bc8f4b2162405c48e80931236400c0968261282e5834a56956324423a4c85a8ff91cb61c749b296bd0f7a5f6402b892a9e3f3d2ca4f892304c2433a9c5d719222e46dc4954ebb9d76248a7d1d19b123615ac49685110a0a24e4be9892f0cf246747b286c70cd226ac2a1955f22ea5c74c0295bf1f46247c7a180b50a6e4e2c3a287472565557e8cd891b0ad624b449786790a0a24e4be9919d1eca19a48d492051e861cacadf4ebb8bea1bf49d657af925a5ebc49086c71d755ebe28289392fa6142c35494b69d77466c48d856b125a144428289392fa624bc33c919d1eca19a44d58ebb2e3a60140a395bf123e3d0c86491a9210e487447697d4ab7f141449789390cf260e29f8d3f10b8e1712ac8d167130e4ed272fc6c92b3324d42119598a43f456cc1e54b5923e3efc3458921247612c413994b49f43475c49157f7a2365fda920d419230947d648e8445088245f29f7d19b126e0e6c1d894db1f7624ac07c81811072072aa16d19b126e41fc362891d2542246420c86b1123e50b47dd84af27dd591648e893523aa45f4b14964522d5502649a836928113fae33e8feb123950b621189292162060477e81cb03a653aca1681a10d2e4e529c6c68d27193fae8ea959721f9544e490892f2a2650cc34588271fd546ce8d989209dcb1cac7c192c4a0475e04be3d2df1fc5414e1859052a3af1b248eb4fbb818e3eec06456eb923e02a49f3c91f1f5a47549f356d1a162169c06351d7a3ae24b449a8379233624dc28583a702461b1c358891f125e243cb688938a3af24b4091919b126e0e9c49a83790a164d54ae0918504e2475c86396eb2b0a1104222844925364ebc497892b1e96527c33e891d08461064a7597c71252565c48c872520461b1c358891f23aa43f485893431dca12348fa96d9256249047d0912c9dcb24d41bc919b126e142c1d3812321ba5a547689430a0473d2c497867d293e466c49b8271123a5f1c74c8379074e048c04a845d2d92408c06890fd1dca39ec02a8059243d39be84994ccadd7475c8cd893704e25bac4968123074e24d41bc850b26aa461474c90b721b6439cb3a848d0d8e1b143588e6f123a247c72f8027030a05f40c093392862447c49783c1239256acc0fc6792759475e8cd893704e25bac49689350a16048c1d38379230a1b1c36286b1274a417c8b5891d123e117422d94311da259d48eb8441275a3d2c8be56eb8e2e24bcb759585125a048c8cd8937074e24d41bc850b26aa1b143588711123a247c8cb91172c3a4734915847d1dce24e422091d51f5a3efcc0f87ff125200d4937517d88fa45f28ebd1c92b7a475cac895beadd71c5cb7556d1a5165b44bd7845d28615bae8cd8937126a24b41d3827121b641fc2858379024659d485b93550d8e461474c95c10d8a1ac4388870b1cde247448f8e5f004e4534a6d93390112452c9fc941320be0f0449c95172176431c0c2817d0302447cbdd91392b56)) (q (ReplayFast.packedGroup 6 0x5fee48c89372336246c8dc88350cf215ac30d86690bb65feac02c46708be24dc8cd891b041e39e42fb891d125a0de40639805240e24a4973951b1ef63e7449094752dfe22c4aec90892a0224645b5918d1ae62bbc703915b125e3b04be48df32e9a5ec484a91b9106a176cbd75095818e00cc0668c2903ca55bc84a57b188ce117c49b919b1236083c73c85f7123a24b41bc80c7300a381c7ce89212dfe5c44be48df32e9a456c4978ec11e9600cc97380cd18522dac458951b1ef65764a3a8aef211254048c68d7326aa5ec48f68835212a0794ab757b19d8224dc8cd891b125a39e42fb920712523deca3a88b12bb2540448c8d730bf217d457788eb109e21346b092c7212a46e42b5861b0bb646a284acb9d212960160bc892d2a8e6014bd8556f9242357ca5097512c2e07ecab7509598be33a40668abd300a60f648f8c012a5a02a4059904cae23117c49b919b123624b473c85f706f2119c1c994db300a247aa8dce7908be24dc8cd891b125a17dc1bc891d21122464b7f88b3231a3e742fc85f5041e2bbc8ad892f1d82546c47588ef227635844169711255a176c2e685dd15ae60f47a5886110ba051c85489290e56425485896d12732124c78f509592324d0c7ae90951e22513c7d5583da2b6117c49b892f105a60f4495892d06f2247484489191ae6381c9a0934f26aa122c24984951be65d34ba090a72e3a24a2ba0c37908ce60145b593d92fbe413c48e8c2912422af462f891f180207cca2e952d16b63fb45b9979d17264464bae905d206e2fe4931926b2236435488897412672585c9c394df18be5de45fa96b3220e5df465793c92fba5dbc98e932317e25e349385741a272589e0bc80c8aa37456c22f892f1d8224ac48e89372dfe22c47ce89212336246c49685f706f239e4107846708ca546cb1390f10726487c8dc9585105a3ebc0a38fc921ae5d0418995792ab64df48b9848b300a247c0f99687267205e489c56b3a5d66014600537d88be456c87891b9123a24dc8cd891b243e56141078f9d12421194b7f88b1105a3ebc7e4974103ca3b04495814721ae016c02b8e79125a17dc1bc83d52be2009caf2937ca8e324b4903803528e155e686387fb2af224a2b13c46508be24dc107919b123624b47ce89212dfe22c448e915b125e3b04495951b231a17dc1bc8e7908ce4d3c9aa962709265acc9d38faf0ff63e2c49490e5240e0234103929123e23b4cbeb93a2a74f247449083791cf211943ff892921ca481c01a8211040e4a449d390ed1da63be483d9386ad6739e422f89372336246c49685f706f211941078f9d12425bfc458891d22b624bc760892b2a364d54249908912325acc41691fd1e96429cb8e8928ad67119422f8937041e3e7449096ff11622474aad8e79125a0de48ad892f1d8224aca8d9627269e3ebc7e4937d23fa3d2c33c9741028e41ecb59537d88be24dcb7f88b11f5e3f248ad8ec1125639e48cd891b125a17dc1bc891d21122464459918d1f3a2484107846708ca56144678835028e4df483d90d71ff2528c2cd9391266e24a4872920721d6081c9c353379232166c39493370e961a8c90254a39242246cb1193a31126224448f94a303e65b8c9c8555b925e4acc85293af1e96561441681472ab5546e49795c1065624a4a8d9585106a20b47d781471f921fecb92907caa3724bca8d87ff275d5bfe7ce892108be24dc8cd891b125a0de473c8c5f041e11948ad91e72dfe421487887bb0f6e24acac2892f2d82461c41690c3300e24748fd814726fa3ebc96a8fc9230a4d3c83e85052b823d2ca1d5807a186117c49b919b1236479c8ad96ff125624bc3db87bb21e23e74490892d06f239e410784670cfa601c48f81f32d5256bc9a7848b25aa4724a8c95f92b1a587ab54c92f2b820cacb5490a4a3f73efc7ce8c2922b6117c49b919b1236479cb7f892b125e5b045ce8465210a20b4a9a9267206e2bbc2e68ad727b25f7c8c395d91d6e2e449868bf92212446c5ad892d08ce1eecc0a8ce90f6e43c42fb8379157a35cc73c8e07123a2dac8448b732a022e3490097792f3a2fd493292fd24e243545f8911125fe441cbbe8caf2d324f24970937d25aa46149a784950a0a37cc8e191fb2e9a41241958f6329ba529c65a8fab1f5a57f47de93d3221e5dc29bec92108be24dc8cd891b125a17dc1bc8e79041e119c23291c923be1be4bff9519123e41ecb5b929129b5430e22f89372336246c8ad908523ce5bfc497882d22762134427892d2b0a17742ed85f706f217e42fa8e7921864df484486c512394df648c92c70d4646a2861c92b21e224b41bc845f126e24a4195953322b2430c24992c70d464df44944f9d88be24dc8cd891b125a0de473c820f22b622d4a4898372eea1bd487887bb0f6e176c2e685dd2b0a24ac49796c1105a3e74a619533230a24a496a913b0d161bc40d38f431e6a49448d452d588ce24b4b1191c325aa551c27884e91f7a5ed4ac954c388be24dc8cd891b22b65244bba892b125e5e647ce9837105a22d4b6095850bba17342ed87b70f761bd449685f706f217d473c820f08ce1194249850529863d2c90a867d10b21bc448e96ab25123eac7e486951f5d530e497882d2336246c3db87bb21e21bd445a94c324521bc29b1d13b2d563eaa9bed37d26c60b0c8589142a98724bc4169585125a) (q (ReplayFast.packedGroup 6 0x4212aa4d6510d924a2c358891ead434dc449b969d04b624bc777892112261aa4a48565facbe24da777d6510d9224e494586b1123d5fa6ae091b6ad3b1b24b4e583ba75a39e4064569dad3a1b1448e569daca258748639371126e24bc489969d30765fa4777949f2d42608473986a9271d5fa649586a91d813bbeb28892f12265874863837924223d2c0c281e903ca07ac9d68eef1cf2015c0e691972fd257c2b08c92b0f7a5842c1dd65123fe47244eb95bd123e2484b4a90c903e65adc9484eefaca258748ff8eef21260de4bf493ad1cf2031c06495f1013e023476289a306523984c1d95492a8e494c1de8ed31cf624e4814930727724f7414a569daca2587420f91ff1dde4dc449b907b124256f4b4e93fd29d55a760d0969ca7fb59448ff961d083e3bbc83d89212b7a4dc449b81ad2d3b1a7435896212d394dc69b886b1123d50a61d1892aacf70e54b5e8e791cc14dc6137850b2ca24dc436286c70d921a8c354891d23fe5874b4a928b2ca6424c20f8939125e24a4487967b1f5a3efc0fa942901324a4448c93fd2b0a572ca879728a7fb0e5449c890f23d2137cb8e918d28064ff2b3dc26f0a160de4b2884412cf64a4410b821f2f7e477c06680cb073e39e4096818509be4eb4a4f8efcacf70e54b3d537186f2594423e91ff094a1b4c20c891ca6e74dcc9b84ed9a006248448f891b23aa515476c8f03276a43ac7579571232948f691e920326e726ac9b9565f8f7a597ab28c45f126e5944489892eaca324bcb288719305e1b1448e54aba9562482805c511025a0aeac17d15b08be3b044959651041e24dc8cd891b305e561441a900b03d24cfc02d80571232051c90892d30d7241c47478599252d3a3e878892d0a220de409682bb295a3a3cbec50718d764b4e48f86c5305e59440f48147125a117c49b882d106a083c8ad8ec11256484423292d320f6248483896512336246c09695692cfa3cf2c17c92d2ca204b4b28892d0a22083ca0b845f126e594484393350d62247a997d5b9265d5946b28820b305d5946b288147255a24e47ce820f08be24dc8cd891b22b622d4a4898372eea1bd43dd87b712564eb47a5892f2b5a21647fc805f2d56521ac17d82f124259440a392ad12723e74107845f08ca456c4978ec112565eb4908907b2ffe5fc496986b1123d5eb64909651028e4ab449c8f9d041e117c49b919b1236119c2328f4b275a4724bff97ad20f6488c8c6964323ce56143dd90d729823fe43539194b05f24bc8ad845f126e594495689391f3a083c2328679305e4eb48c688b523925ffc8ef922320f62482b28d65112394ab6956850512594ab649686b11f3a083c22f89372336246c233846522b6247c23b92ad2b265b6c7a595df123a051c969946d041638ec1458921116a5244c1b97752c661eecac2892b125e072c02f8859242a218c43289191e5a3d6c7af4e3b923e11dc8ad91712e7e38ec8ea815902be592477e90cd20b213f4bba83c9078a52e4495546da392477c37a946d02b24162aefc46508ce083c7ce891f08ee4ab4b6d867d125d5b6e48f93ad2392477c37a946d22e22484b6d84b92671564e8ad845f255a3e74ac995df2759564e47996c1125d577e33c892ea55b247c23b845f126e119c8ad892f255a4724aef982f231a41b4ac991dcabbf577cb28891cabbf4ab48e4915b08be24bc760892b123e11dc1078465028e577c0f2914f02c64754aed9073219607341e49562a29f4ab48e4820b2e7d577e0a392ad2392456c22f892f1d8224ac48f8477041e1194908907304165cfa956d15b08be24bc760892b123e11dc7ce820f08ce11949d697f11e9619e448e814724224ab4839939b2e7e577c0fb91dd219541ce8ea8ef51e1241ca956c91f1f3a117c9d68f4b2fe224744978679028e4b4c232820f22b63b044959211280e0a449568163229e475477a94b91e120f149c452ad923e0a4462f892f1f3a117c49b919b12364eb433c84651e965fc448e814725a6083c8ad8ec11256484483d8c27180251745b5974f173a445457789212a764f64bef8b5b16e62e4c9868bf924d64354888903724c6446ca03847708ce4e6c80b92ad03963fe402b805b1d1253ec7d68f09271247741e281f72b5638d4b6f4e898932125c0a3845f126e466c8ad81a11d123a1c5c295730d4e4d92956c499092e117c49b919b123611941078f4b028e484483d89212a76309ca038b9d22b65614221895f255a3eb477f81a1033e3a245c29572a9ab0334a6a95809f3b119c22f89372336246c2fb892d1cf23e7449c915b125e3b0449595471d520de404694db0d62247a7cec6c508be456c7ce892b1d8224ba7cec2151f395526aa4892c9f3b317c7ce8c2916d6117c49b96ff1162546c7bd95d92e9e2484a3a96a5206e2e448cd8aef1cf2246c49685f706f22474844950120825f7c5ad8b73171a41745fc910922363efc8c6820f1c0e119c232915b018e03349739207006624a465a9711125e60147608ce92ff62e740a3948b27365f04bbc84950a0a2fd46f992fd2e9a435488893cd2ade395472b8e59032e5eac22181d2aadf30a44908abd1ae624b4ab7983d20922b5c56a80eb01ca52eac1ed83d04562ffca5397e52bfa02bc053904caf8339e42fb892d06f203344909355230a5f041948e7b1d2624eca5c8f209d2724840cb8e932771) (ReplayFast.packedGroup 6 0xe8c49650099236593c48c90db26ca5af42b89008a1b74ac4096892c9eaf3d5c86d5651a74a24d422d845d2ca2247cbb9916b22b643c47ac93471eae436a9a3d409274a24d422e891b024250c426096749eb33d64096892c9eb33d64496538da4fa4e327acc91d21e2247c7ac907f21b63d5e48e81e923e93d66adc92b121e224e4849891f240642ec8c29623077a3d647ab87b926723984921892b2c1a00d448c93471f2224a44978f8f0ffe21147d792a70d5652d489e57eba74a24d48b5977312725bbc22e90932336246cbf587bd0f76234c496892b217604b4b1190a2afd7466c48d8935274a45ac48e977312725bbc261845d22b65024496812d25625fac949892eafd7246c48e92b1273e5564af697eb1232239c8ba9335043e52aa949d3651ff24e94265891d201207a448c97452c9a24aaba2d3a5099624d422d891d2ee624e48ad916b22fa55940e7974511ce480c4169284addf247449b919b1236456c4978ec112563a1c3dd892d025a428ca0b812d21265c34b778eb52c453a1ea4181e9201624b287dc6c9126a1444496570b8d9224d41bc892ca0f31ac448f86c50d8e1b2438c870d0e2a1c6c83c8379125941e615482ab055a24dc8cd891b29c24e948b5977325625944849893920f25a7401589192c9a24ac49690a32e161eec87d9419125e4d6442493e4a1f724e4983825512415a76b4e9120a58704841cd9430a9c743c41d3812d0746246c958892b26ca592ca71575988b6475483f89b708ba431c24b8423091a1064a75892f12523efc95b9031214a5d6449c943d109224ac8d0959703d24b0c87d891aaeb309f4bac50fb925e53ac20c94f12b2e43ec0e981cb006e00acb658e871ff23e1c80c92852525500e8e486f52806501449093392d993e0e4db892f1f0661264878939239a24b27c1c92f03d607940f48f4b21b6594436386b10d92116c4db845d22b63e0c49097571e224eb44948e7930913e0e36481e903d607944c18f4b136e502436286b108b61174b7384b323aa4ce47d4926f2f760804013847d091e43cc83d8fad23924edc9d680131cf25f62788d0db0d8e1ac4bab93ad1e2239e448c892d00560de4b3a91daaeaf4724ade97569e231b248eb891b0b32436c83f86c7275a39e42fa85f9125a0de491591cd2dfa46149aa9675212639849018939248642ec01b8035004e2124422962328224a9c3948fb30d56541493b93310d1624ac788913b26863e0c9a050d1a3ae07a44db827121a224e438687150e3657248cd86c708b611748ad90c7092e4c9cb0d92a1019a24bc9f7891920065bf486d90a520fe50b442492c92a25412e24b904aac8b24d424686c52c8941de83b926ea2bb45747d0547186ee0caca38564b8ada592a7f9c3b91fe53a9665b8cb505da0ba494354f784be53da919d23312695dde9ec97df209e2e449868b5b16e62e34bbc8bf525d64bfc5ff8bf124e254b4bbb5033a6d625d481953639fda5e74bd3c921185251d4bd357a9ac0a4412c11c39f304540ee9eb97df209e2e449868bf325d6441cbbe8b5b16e62e34bbc8bef26464c74bb78cab1986499c5fb926b21aa44448899263223632bc9e4969925c254842da8ad720755426c0a9508a27b0e8c89e57c5af8a2482a84d3d72fbe413c5c8930d17e64bac883977d16b62dcc5c6977917de4c8c98e976f1956499c5fb926b21aa44448899109223632bc9e4969925c25424bc396052f513e8e8ce920d12520dd480756e38a224e929b8d371028e1b1448e57ef973a20d4aaf531fa6ae4ef48c6965ea19335cc821583ba3920894c1d58019cf2485ab4dc6c90d625a6ab20d64127595a7611480c8a6e359449b889371c0e466c48d8aef2d3a5f4c2828511127224bc62f86c50d8e1b2435186a70d3a1ac4354891d16d62af46f9891f18023b04a2e974f2e9a54b49eb97df16b62dcc5c9975d206e6004b50825b28ea4324b3f8b8d013e023404c929120ba5814a508e6d17f25e74935926525f6416c88d8bf525d64bdc888931f1852441cbbe8caf27925fbc8dc8b9d24e22fc4991931d2ede35ccbee57ef985224643588c0118be24bcbe9919b12361eec6b997dd2ede4c749918bf124e22e7433c88350ad6589475d97ef2dc6465473c85f924123e8c494531fae9e24dc8cd8aef27ae5f7c5ad8b7317265d745c6905d17f249ac82d8bf525d64bdc888903725f6446c7e28ec11272246c45a86f529224214b6087bb105a2e746b9927117e24c8c97c977d195e4f24bee976f26364c7ca80952126c55a8649c89372336246c4909697116a1bd4a4890850f76173493e96ad27596006760892b123e24dc8cd891b06f259447e1980127ea5a8486489212d2e52443dd927cad430de448f847f01665a8420f8ea5041a0824a8c91392392576c0be91d52d0e39e49d686792ec641f4b1056a1830a05ec065820922713bbe98e976718525e8cbce564d92361ef4b2651ffb0325e3ca754f65905a4d027d1c9192336246c2b59003125e5f4c8ce8fa3109a213c7b2893d0cd23c5c8d451f79d423aa4a50839323ed5a76b4e825b12424dc449b919b1236594449789130d9247fc8498eef2d421eecaa484e9260e1f4493e869d2d2d55269b889372336246cb28969d04c2096c4978eef124222d4b2f892b0d9247fcade909312260de48518e79275a55248a288590d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d745fb9113180249ac97d911b1be63b84c0c84a7280a12c47838b8d275a24846138ccf20ba3d2c33c86730d0654ec2d785b721aa2fcc77e8b9d1fda495488892eb098e5de4bce93cb195a441c7048bef24ca331cbbe974d264649c49708cdf19524c749858cc32ede4c8466d8fcf2c6a419c8644ee18d8a2474b8f8e5f125241fc358891f126a5c2cae88ee1125a0de494592a92dfa0304a7191b38dea46ca770c935218a246c36286b1123e2474b8f8e5f21f224a4ae5803700562464ae88fbf1dc23c2483f970b1dca44ec86893ad214a500c863837327494346358891f0d8a2474ae88ee100562464862891b006e397c4948f4b0e1219e443194f71eb6248493e87291f224a9449692a92516480a772c6c5123a00ac48c90c512365b2c01b86b1123e397c49495cb126a5c2c4188f871dca3fe4952892d25524a2c868979527593c26494891d1e125ca43ff872b2a1e4a6ca248f5d110e19e4a7b95e0aba324d4a7595d11f59572e48e95850882112422295cb23aa24ac497961921be00aca8289191e1318743189728a1bf49bc87e9030ac335b2c49690fd2c3143e6362891d2e3e397c49486b1123e431448d8935125a587449790c7083e106487c844108924c9c4958feb2d96450287cd71f0d8e24d4496837925521b1448e86b1123e431448d90f91ff24d9c8ca90f120061664b6586990196246486f82292672017c80b892b037a1ef485b50f9ae3e1b1448e8e5f125224b4358891f2516587449a8379255224bc87c841f2e163c2438486f5280643448188921073e097cbad4f09a0fe4eb47a586790396074412f8f0927520684a7550f9926a1b1448e8419083e1b1c1bc907f0d62247c862891b2e165704ae5877912560e8c8198ed12c1246547fc90f9123215ac86894e3a75a218490150d18dea5d1c490825f039943e69ab8f070d8a2474358891f126a5c2c01591611fd643e2b04c92b20061664b6589190196017cb04571f926a142c49650f9a8064eb2913c93529d6489c87c50fb926a4dc449652b7af3a54847f450c5ae16475a9fdc93506d24feaa49d40d2e9955de49a957729255c2e38c870d0e2a1c6c36486b10d8e1b1449a891f123a5c2c2118929218a4adc4968511025a4dc487d891b233624dcb8f80b321a25a5287dc12d126a144448e92b7123e43ec49b918120625614b8f80b308fe5a54064917522b605f40c2818112325eec89c94e312421a3c8e897592bae3bf2b8fc937025a24d4288891d123e5c7c87883a3072a0e7c804892aae3f247449a8937230240c4ac2891f21ce474485b848d2eb212bc8c98fa929b65ac60648e672d6143ee096891d084624a495b92b10a2224bc20c90c72336518c87d892b03d25c7ca0b95c912724cd44908e871e523d4c7a896ab255621149b096bd00be4a5c9aa90072482246488b8f6527025c3446a8f66a6c324749b089192e3a4a1490881cf0886565a743d417266a5c7c49c81e92b92518c49592b7256224bc86388830f763a1c94b88e7230211240e7882d250a4292794c9211e5e56943db8faaa9e356144978419083e3eb47df91a103d253c2797c9211e5e3ca49c652b786f224b2862c6c9126a43141bc892ca18b24b4155871b0e2a1c3438c86c90d621b1c362891d2e1609a449b90c512364ac449a892f055a0a7ca31892b256e40c44169585218e429487d8255184e300448f945d16d65d3ca968abd27ae2bbcbef8b5b16e62e4cbae8b9d261a2fe493590d504c22f9c5f992eb220e3f5c490953b1fda5e748ff8b8d2ef22fbc99197671faa5a642118cb524ca49c498593151956330c670903724c64bd49e692e11c0e0aa44948dc71be635cc85195b713460cb484f80c9018e02a49fc893928f222d489d8f370d161aac9419697110640762d99502a7f31b2449a969b28163ad49fc509f925e20b4490892b1b8e106420f817d030200ac0138919213e24e491a901d220656ecbfc83c927aa1aac81e861d2fce44aca03932aa13f20b44119585124222d484f913b250a4a9c34581d10d56235494b5677acee247aadbd2b11242518c495892f123e39cc94395f1252e0e741c9817d03024ce487f81d12b6e24e295bc423125224bc48f95c1125a0de495b95f1073a0e4c0be9677a672536c879911f1cce59da87dd0c725665704739892d2ab20de448c802b2be146062118929125e4604b7e5079884624a449788390ef240c2b85c6c9126a5c2c1bc892cae175c2c15482ab055a1b1448e86c70d62247c364893522d65a7401a892904d241e2b85c6c50d8e1ac448f86c9126a1c64386871b2e1643ec9d2916b2ee6456c49c96ef08b65facb2892c31eae41fc2609203268e24aca5a8929125e247448f8849108a57541118229125a04b4b13900aabab41fc48e891f03d2448401589192baa45f47849739039e246c86d9296abab4b24aac943302425752a5ac91d006a49bc01a8229019204b449653478d925c2c87d916b0e1a1c6c358891f0d8a2474bb987150e321b1c49a93a512725bbca04845d08b65facb2892c31eae41fc901847d201212bc8ea8fad1f7e24bc9a38929006a49ba9a3c849256e44eca1b87ff2535402699c8fa9234e2464b27812128614b0e38d870d0d921ac436386c52e1643ec38c8935123e4e948b5891d2ee624e4b7797eb2ca21174a0484c91eb224ac96190089eb3) (ReplayFast.packedGroup 6 0x30045f386c516d6247448f945d218a2bbc3638abd2a5a4f5cbef8b5b16e6246c490953b1fda5e7488c95e324ca416c5f79323263a5dbc49786792e9e2e4cbae8bf724d64354888911325f6446c82e8bf325d6441cbbe8caf279224d41bc8e5f22b637cca1490a527ce1bd4c0193ad1cf24ac29f3c9351be643ec362891d2e16317c3588c0117ce2dac48f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49ac61390d52222246c490953b1fda5e7488c905d17e64bac883977d22264bec88d8caf2792578c932905b17de4c8c98e976f125e20c472f8dc708b624e491a91032ff24f5481e8d73125e20e4b4c8cab084632d46618ce11252371c97093e6a85324bc41c96991956108c65a8cc319c224a46e392e1121e215c49c92351ae636f488193d5207a4f9ebc5962d29d632fc7df8ca52bd64682c01c831104e2124c01913a9cbf1ac448f89351cbe24e427f847727ce4aa272fc9351cbe142c4964ecd925e19e433393ad11ea4672a1ecfed2f3a2484a3a8c292f4e4c845ce930b0ad640fc9724e5f8d62247c49a93e7255211dc72f53e7926a0de44964e5f8d8a247472f892927ce4e9495490c7212624bc487943d1d9a39e4388892d264e0e54a1483bd23093b36a1e893521f61b1448e93a5125e243c9549093083e431c72f89290d62247c36393e7218a5c2c7668f4b0e1219e4896891900560524b9a9017088208a406590032772447426f825f124222d48a2885929ea24ac02f963d05f606b49429183272a2204afa869726fd53d649088b512361ef4946936511023fe4a7a53b9872a24b2766d3ad264e472437a97471242097c26f8ecd277150f649a86c5123a4e94497890f218e397c49493e7287a1c2437a93271242097c9b484df28c63d64495543da87a43ec362891d274a24bc48792a92126431c358891f0d8e4fec72f93e7218a5c2c9d68f4b225a24640158149202e08a48d3918f019544b63418673121e24a448d8599225a11247ac92c7223a137c4308845109242ccb8e825f254e44ec490868b0d5643dc441927d255646ea896c91b12565844896964ea58f11247ac911d09be451496350b3921e216443088eb216611247ac9429a23a137c98392c784be2482859d611216644b68789128a87b1b1448e93a5125e243c8638e5f12524f9c36386b1123e431448d8e790bea17e43858711249a5bf4958892d264e246481890a5109e21344228849254e50f446891290746598c495960d225950f648c92a7287a4b1c74c91a904be15b4a1484dea87b24bca1e8faf125620b41d191289d333a6449053e7a1f61b1448e86b1123e5174363952d16d630045f390c515de246c6f989352e16317c83f93e712723c2473c85f50bf21c2c38b8711241224b44948cb506f2142cb0e892f2dfa4aa495890c7083e47fc81890a52126213c426884510925334afb8fbf2ba212c425789211e6e493474cc68b123243dc96385cb235157deba78abd27ae5f7c5ad8b7317265d745fb926b171a41745f992eb25ee4444497892d0a160de46b9893920fe50f47d791a1125633a44168b9d21463824b5197791da2490cba6825f2bee2fbc4909107264654ecbbe931d2b1e5a64bb7931919563a629f3c91f126a13fc23b84a9094e4fec91992a92326107c20c837327ce3ea2784cf09121e24ba784c9351e12142c49656b5926a53acb5a4f09925e3c2487d90c512361b1448e971f029224642cc89830296050c892907f2e16317c5f38b6b0d62247ca2e974f15de1b1c55e952d27ae5f7c5ad8b7317265d745fb8c0124d637cc72f95d1255224a465a8edf3032129ca0284b11e0e11048498b8d275a480ca668921184e333c82e86790ce61a0ca9d90d517e62e747f6911125d65de4bce910717de4994bbe932324e25a6498e930b19be5dbc9908cab2c6a330c66e90671ae6563cba68e09098e5c74b08936122764a5c34592450d55563eba793d72fbe2d6c5b98b93171a41745f992eb220e5df4bbc8bef26464c74bb78cab19863fb4bce926524e24c2c990963519ba5d745fb911324d64bec88d90d522224f34b4c92e112325e1c8218d5f1f9e4b7c3ea958f24a95c7e362891d0d62247c862891b126a5c2cb8f8e5f125232d487c95cb125e3b84a71841f23fe24b46b9837925164aa48498f331e9607940f5817b28924eb4ae087792302472437a940528065d1c49589212ba20e7c12f96cd03fe3efc81990e728b602c405e93b71c925b24a0882cb2316246477ed71d22753cceb858c5f21f62f9c3628b6b123a1ac448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee444c600926b25f6446c5c6905d17e64bac97b9111279a24bc83f891b1be6405c8ea940509623c1c9d694cd1242309c66786790ce61a0c799953b0b6e441c5ce8efd24aa3fb4bbe9779098e5e74b4c8ca917de382493292e119be330c991974d24e2336c98e930b20ce5dbc9908fcf2c6a410aa24c92d0d8a247449a971f218a246c358891f1cbe24a4ae5892f29c6107c863970b1e9651249d690a50dea5014a0189212ba20e7c12f8fbf21ce20b489d4f09926a0de44964ee1ae3e1b1448e89351dc2107ca71d61d12593b8687d86c5123a431448d86b1123e1b1cb8f8e5f125243e465a970b18be2f9c5b5945d2e9e2bbc55e952d27ae5f7c5ad8b731726)) (q (ReplayFast.packedGroup 6 0x26dc8ad8df32a52337c9a08f4b0e221c24339868329d211dc8e591032d8a431c8ff8419125232d49328cc324e2336c9859067264258d4bc38cd720ca4c4c6bd95ff246a4f5481e8dbd1b765fe442c84510e463fac9bf802b2c2557fe6e3892f1242246ca12903d27aa41ac7059305264a58046bb8fe120c644de9178fcf193a326cae687370e7e44dc8a0869921ea551646090f6a9d3309c5b5891d28ba5d3c577952d27ae5f7c5ad8b731726246c490953b1fda5e7488c905d17e64bac883977d173a5de45f79323263a5dbc655975d17ee49ac86a911122264bec88d8caf27925a646f9893512725d34a74922b2e9245f448c98192c9e49943dc9271302a5512a74d74f15de4f5cbef8b5b16e62e4cbae8bf724d6309c86a911112362484a9d8fed2f3a446482e8bf325d6441cbbe969919be2e74bbc8bef26464c74bb78cab22264bec88d8caf27924b8421191ff196a4994661927119b64c2c83393212c6a5e1c8218d5f1ac25284c0a92df0f9a1f443dc94e92bfd4d0649789212e164d0473c957f2cc224e2abfd3411cf254a46b9970b18be309c87d86b118022f9c3628b6b123a247ca2e974f218a2bbc3638abd2a5a4f5cbef8b5b16e62e4c48d89212a763fb4bce911920ba2fcc97591072efa50a45ce977917de4c8c98e976f1956371c497975d17ee49ac86a911122264bec88d8caf27925a6449a83791cbe117422d89b722b637cc23b91cb22065b1486391ff125232d4932877924e24c2c99097872afe5ac49d6975723895ac6ba793d72fbe2d6c5b98b932eba2fdc93590d522223fb4bce911920ba2fcc97591072efa5a6466f977917de4c8c98e976f1956330c66d906724ca49c498593212c6a335c83293131af6444c97d911b195e4f24bc3890f246a4f5481e930f1b7a5234bfc8d7710ae1c8c7f0937f20c618c4917972b25bd55fe20c8e791b8e24bc1bc891f07ba4774abf96eb234e3b8c48c948d2c9e40f43b593d52062243c91a53419ae624bc1d186c7126a0de472f845d136e1b1448e86b1123e4d548c29471196a4d044879849127212341dc9011a3ba404499c96b0a6835c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49ac61390d52222246c490953b1fda5e7488c905d17e64bac883977d2d3254a466f9429173a5de45f79323263a5dbc6558cc319b6419c497911325f6446c65793c9126a397c22e845b1be64d04a9a926524e24c2c99090692f0e54f48819640a0d3371c497891f2e9a11dc8ee90112ff245a481e84f120d154f6613945d157a54b49eb97df16b62dcc490953b1fda5e7488c977917de4c8c98e976f24ca49c498593212c6a5d3c5c9905d17e64bac883977d19565d745fb926b21aa444488992fb223632bc9e4969925c20de4bc390431ac2528496f83bd249a54f4a6d5341905e4d02a14c92f0746248487d86c7126a0de472f845d136e1b1448e86b1123e2dac6008be7218a2bbc48d8df32e16317caf18679285247349159409309224e4ba695bd275a39e4c0091851ae624a4ad1912b2dc2570aad1ce7925623584c0a94a1077a02a4926960d123215ac31595a2a25739e4613945d2e9e2af4a9693d72fbe2d6c5b98b93124254ec7f6979d223241745f992eb220e5df4932905b17de4c8c98e976f19565d745fb926b21aa444488992fb223632bc9e496992f0e5f749908fa9249a536c9858e65206a4b92a14d70b18be309c87d86b118022f9c3628b6b123a247ca2e90c515de1b1c55e952d27ae5f7c5ad8b7312362484a9d8fed2f3a4464af1926520b62fbc991931d2ede24bc33c8dc707465d3c5c9975d17ee49ac86a911122264bec88d905d17e64bac883977d195e4f2449a83791cbe117422d89b71be6108c20c8929285257048c0877926d635cc73c92cf2cc31bd448793aca59f24e491a910323ba4f54bc596eaa85324d487d86c5123a106472f848d218e5c2c62f8c270d6230045f38b6b123e51748628aef0d8e2af4a9693d72fbe2d6c5b9891b124254ec7f6979d2232578c932905b17de4c8c98e976f125e19e46e3974f17265d745fb926b21aa444488992fb223641745f992eb220e5df465793c906f2117422d89b722b637cca14903126961c5c4878939246a35cc88193d5259e4ac488596612a8e4ce448c96eb019218aca82978aa59f24e48818d7318022f9c48f945d2e9e2bbc55e952d27ae5f7c5ad8b7317265d745fb926b184e4354888891b124254ec7f6979d223241745f992eb220e5df4b4c95e324ca416c5f79323263a5dbc6558935084632d46618ce1125210648638dc722264bec88d8caf27924b8408e92cf22565234a75903d2f1658b42b88cbf2f965b72895c9392206309c6008be7123e5174ba7952d27ae5f7c5ad8b7317262484a9d8fed2f3a446482e8bf325d6441cbbe95e324ca416c5f79323263a5dbc6558dc7125e5d745fb926b21aa444488992fb223632bc9e496991dc60564b7591dd225636ec9c4903d09525e1c99c93212dbe4c2c3478e8b25ca575c723512b923e05647df884b108e44ac84692c926fe1aac48c82d10d1e00ac0a2805f227202f49a652cf927224d41bc90030b325b2c48c80cb0162464cabf8ff3077212a414793892e624b3c029800d028a407aa14d0c72e16317c61390fb0d62) (ReplayFast.packedGroup 6 0x5984c249235218e4f5481e94612ff15b7649090c5123650a449590fb288224642cc91410b6e16bc2b696dd1ae6339ca9d8c270d8e24d41bc8e5f08b626dc8ad86c516d6247455e86b11802247c577970b18be5e3c5f3945d2e9e54b49eb97df16b62dcc5c98fed2f3a446482e8bf325d6441cbbe926520b62fbc991931d2ede32ac48c975d17ee49ac86a91112d3237cc49a892f1b8e5d3423b91cb2d8a431c4948cb50ef21c94ae68cc31eba32946708cbf26323374bd093131af642b4315861d0c6214945ce945f25b240f497992f127aa418c802906120d635e4b9150ad92521de43928f5d0a86151c85686ab2ff21b6436f903d27aa4cc491a5441a85224acb858c5f21f61ac46008be70d8a2dac48e891f28ba5d3c8628aef0d8e2af4a9693d72fbe2d6c5b98b932eba2fdc9358c2721aa444488992fb2236246c490953b1fda5e7488c905d17e64bac883977d195e4f2449a83791cbe117422d89b722b637cc8d394a128824c3c4978dc70b3215b4bf191412f1e5b74863848d084616bc2db8d7324ca5d5c4948cb520b61de43928bef1eba4c8c29485470a864c7485686ab2ede1a2c36f940f28be40f49ea9235121e4cc69988f5aa88324d472f845d21f61b1c358891f0d8a24741bc91a7294200aca148ce712565c2c62f8c0117ce2daca2e974f218a2bbc55e952d27ae5f7c5ad8b7317265d745fb926b184e4354888911325f6446c48d89212a763fb4bce911920ba2fcc97591072efa32bc9e489b71be639e438b8711249a03246b9910b072a46147678ccf28822e74bb4974ca8831b1448e802b126a41e4a65922aa61f24d472f845d21f61b1c358891f0d8a24741bc91a7294250a4495970b18be30045f38b6b28ba5d3c8628aef157a54b49eb97df16b62dcc5c9975d17ee49ac61390d52222444c97d911b12362484a9d8fed2f3a446482e8bf325d6441cbbe8caf2792116c4db915b1be624bc6e3930f2bc615c433c883924ca416c5f79323263a5dbcb308939246a11dc8e593d52d8a431c4948cb51ae6503c81e97f90c5a5102a07d6991956330c6708ce712564b8448d962d281a32fca078ca52b9a43d4b6e530f9b8e24bc49a8e5f08ba43ec36386b1123e1b1448e8379234e5284015942919ce24acb858c5f18022f9c5b5945d2e9e43145778abd2a5a4f5cbef8b5b16e62e4cbae8bf724d6309c86a911122264bec88d891b124254ec7f6979d223241745f992eb220e5df465793c92d324b844db967108b637cc5ce978f02925de49328bef24e24c8c985931d26425dbcb1a8fd3195633146708cdd26325e8498997e3091a108c4948cb5261e5d5c9d68f4b0ce61a0c7f590fd217a057c0b1976119ae5e047f08d7d1ff64c04ba64ffb99c24c64a508cdd2f424c4c66b97811fc235f4490891b23ba129ca468ffb25da40f49ea906b1c164c1499296011af244dc802576199a2333cbb0830f061241d48ec4ffba46a4e249ea8f03207a333c97657578dea5d5c7fd91c4a61f5d3c9eb97df16b62dcc5c9975d17ee49ac86a91111fda5e7488c905d17e64bac883977d2d325de45f79323263a5dbc655926524e24c2c9908fd3198a338498c963519ba5e849898dc7125e444c97d911b195e4f244878939246a35cc9ea97871af640f4987948d1aee5cac8118fe0afc71b1449a970b24566124ba495bd2fc5607eb859849303d469e05491a6a8535c2c62f8c2721f61ac46008be70d8a2dac48e891f28ba431457786c7157a54b49eb97df16b62dcc48d89212a763fb4bce911928522e74bbc8bef26464c74bb789351cbe26dc22d978f24ca49c498593212c6a5d3c5c9905d17e64bac883977d19563f4c6628cdd2eba2fdc93590d522225a64670911325f6446c65793c925c259c422e8df31ae654a467494672e9a5e1ca5080a926325e849818d7b25de5e0466b8cd1199e537418291d51f5a081489c90f3091a5914746926f03d6009cba85671926a106423e922aaf1f24d48ff98192f1e59c49155467aa5233a46b9970b18be309c87d86b118022f9c3628b6b123a247ca2e974f218a2bbc3638abd2a5a4f5cbef8b5b16e62e4c48d89212a763fb4bce911920ba2fcc97591072efa50a45ce977917de4c8c98e976f195611246e3892f2eba2fdc93590d52222444c97d911b195e4f24b4c893506f2397c22e845b136e37cc23b91cb22065b148ff8419196a4994661927119c24c2c98c93212c6a5e1c66e97a1262635eca33982d246a4b3c9ea90a32f1640f4a9c930f02560474b758dbd1b76529c6bb845726723ea47f0951121d25e041708fe3193a3f3ac16c6b1123e24d423b83a30d8e0de472f845d136e5c2c37a890f275a39e48c2910b2a8e536c2789168a8cf5a6465591031ae65e1c48f847719d20de448e8f4b28ce509481e93d520d6382c98293252c56334466794dd294e0c1417c8feb2b2e5c0c019802705220a3cc169646a8cf5a6465591031ae65e1c674891f246a4b3c9ea90a32f1640f4a9c812b023a3fac6688ccf004e0c14a3355299ae65c2c62f8c2721f61ac46008be70d8a2dac48e891f28ba5d3c8628aef0d8e2af4a9693d72fbe2d6c5b98b9312362484a9d8fed2f3a446482e8bf325d6441cbbe9429173a5de45f79323263a5dbc6558dc7125e5d745fb926b21aa444488992fb223632bc9e49699126a0de472f845d08b6))) (q (q (ReplayFast.packedGroup 6 0xde472f845d08b626dc362891d0d62247cb8593ad2cc24724ade9757127245a491580a9224e05f4065581f9cbe50a426189210d62247c362891d126a26dcb38845d08b6607c24690570e121bd476a9757241a24e422896eaa0af5c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49ac61390d52222246c490953b1fda5e7488c905d17e64bac883977d2d3224d472f89b708b65e3c932905b17de4c8c98e976f1956607c2118cb5198633846e38929091a24bcb17811d02563e5ca1484cb099e130c88992fb223632bc9e492e12ce20de422e915b1be64eb47a5949f173a49c4985932120ae440c83388e7116a555448c802b234e4784b9a91dd1e0a4e22aaac91b0b324544aaa9364a2c7017c8b15067ad3232ac6618ce12c6a33748338f4b123e246c3db87bd11a61eec6b9892b19d25e84b6f8feb1dc6537466b97811fc235dca0a978b291a58acae693251f9e4c1491792dd200a41ac6ba8e0d24d23f6c9305415923643d479456df924200ac060818102fa24640e996df2e3a1a3ca0a5057ac6a33748338f4b123e24e481c88b5284a4a34473892b19d21eec6b998152c5a40f482b9305264a58ac6688ccf29ba529c17c8feb2b2e5c0c01395aab03f24bc7cb8e5f2852133c26689210d62247c362891d126a26dcb38845d22b6431448d970b239a48ac49c90932b7a598445a94cd228a607c7a586730d064a34473886110ba24ac3dd97e32c462464819859906564d82b17c92f218a246c87d86c7126a0de4362891d25623e5c72f94290996133c26689210d62247c4db967108ba456cb179383218e1234211918125664a6c9d78f4b0e1219cc341936122164d949cf88e72aab5004aaa510b86f2247ca979185221640429b0c9291242246c49c88b5251a239c49587bb26c23ca47fc805f255646548dd8918a70758bc72f9429099a248449a837908ba26dc8ad90c5123647349158939212656f445a94cd11ce1eec9c1562fa18a246c49a83790d8a24749588f971cbe50a426784cd098624844db86b1123e5c2c46d88352dae4d944958ff92c5e473491589392b7a59847a59744ac5f3e5c862891b126a0de4362891d256250a446d93651ff220d472f84cb099e1234b178181030a072ab17cf97218a246c363893506f21b1448e92b12852236c9b28ff91cbe26dc26184cf099a5b5c495883509962484358891f2ce2117422d970b019202c405480ad26725d5c9d68f4b1fd6073c17d81a9280e58ba7cbce5f2852132c26784cd124243ec358891f0d8e1b1448e8935136e59c41bc845b22b6431448d8e790e161c5c38892b126aa57047cb90c7091a40c4a3190a5256624bc468892b105a0cb472180c9018e02a49fc893922761a2c79b86aa9c8720b40138181030a05f40e995ad280e505472197d923453e5e72f9429099a431448d8935136e1b1c1bc8e79230a1b1448e92b10e2e1c2c2fc85f5124211748ad91cd245624e484988b5260e4514b1183bd0fa61eec9218e6111ce246401a8f97125224bc4278849105a4a9c74c8faea8535c2c62f8c2721f61ac46008be70d8a2dac48e891f28ba5d3c8628aef0d8e2af4a9693d72fbe2d6c5b98b9312362484a9d8fed2f3a446482e8bf325d6441cbbe89351cbe26dc22d978f24ca416c5f79323263a5dbc655975d17ee49ac86a91112d320de422e8df31c1250a44958ce7288224646b994611cf21c5c38895c324e24c2c9908fd3198a338498c953d22620324063966301524fe4ba65131ae16317c49a90c512362bbc87d8be70d8e1ac448f8c010d8a24745b58e5f08ba26dc22d89212f1e50a44959441123216646b994611cf21c5c38895c319ce5174ba78abd2a5a4f5cbef8b5b16e62e4cbae8bf724d6309c86a91112a763fb4bce911920ba2fcc97591072efa5a64932905b17de4c8c98e976f195649c498593211fa6331467093192a7a37cc01b80352a0a24a430e872522624734ba65131a18e46048529343125e4a6c7c79436aa7b309ca2e8abd2a5a4f5cbef8b5b16e62484a9d8fed2f3a4464932905b17de4c8c98e976f24e24c2c99096352e9e2e4c82e8bf325d6441cbbe8cab1fa6331466e8e792eba2fdc93590d52222444c97d911b195e4f24b4c83792f0e357ca5080a9019254f401a8cb4ab87431448d85990d8e24d41bc86c5123a2e7431590792a0a570c9155461a85224ac862891b288224642b690fb0b3235cc673970b18be309c3588c0117ce1b145b5891d123e5174ba78aef0d8e2af4a9693d72fbe2d6c5b98b93124254ec7f6979d223241745f992eb220e5df449a8e5f136e116cbc7926520b62fbc991931d2ede32acbae8bf724d64354888911325f6446c65793c92d3211748ad964f22821ee4c0a946122621c4ca06978719a24c843b2930b24e22e74aeb862b2dbb1b743345131924216dc2d7891918be2f9cba793d72fbe2d6c5b98b932eba2fdc9358c2721aa444488992fb223654ec7f6979d223241745f992eb220e5df465793c92d32499482d8bef26464c74bb78cab281a5e1c6688ccf26421d64985927125ca2e7481a92d92bae145c36c91312759518649a8e5f08ba431448d94291256510448c964f0f72605449094612db9605688198151271518649a8e5f08b626dc8ad8df32e161c4c4978dc72e9a) (ReplayFast.packedGroup 6 0x541449583a32dce24baa7bc02b123200d449496cb1e96116c4db915b123e44940ba967f0d565414879892b2cc6112449786792dce53daab2cf4b2f722474143828904464e6c8909125006e00d4b659505125224ac1d18449125e19e4a7b825f2aca548ca5c973105ee574a98bc6c5123a1b1c49a8e5f136e4064915984906f21ac448f970b262e00acc1d89351cbe116c36383790d62247c362891d136e59c4a149849203248ac8e6893924764c5c015940908ba469c7d484b30d8e5c2c83d825f2996488c06486f52fa94c5e91d86c5123a24d472f89b72032473449c86c70d62247ca04922b309250a4b38837908ba116cb85931720f6097c4c1959709623e6491182530dea4eb473c969d29aa05d405f90f29f3350a498b86c5123a1ac448f89351cbe26dcb389597096240644c197b90286486412f845b20f624647cc90c5123616648e68939245661241bc970b23920a1c11193ad24de24bc73c803500665414494892b07465f64a91830123a64ef4428919ca62f246491d86c5123a24d472f89b72032473449c86c70d62247c915984928520de422d970b262e43b411191d51dfa032473c93ad0dea3e5a77ed0fb12323e64358891f0d8a247449a8e5f08b64754a1489b7203248ac11190c5123616648ad86ab2476424c8e680352a0a24a449583a3125e5b9e49c825f1f2e5b9c3458efd228943b687d90c51236166472f915b1f321aac91d970b0d621b1448e891f126a26dc80c91cd12726124a14967106f2116c876939b21e600d401980272a0a4724143892912564eb41d18e792fb224bc83d825f0892015c7c181cd2e3a20d42b598391e8219a298bce5f0d62247c49a89b720321b14915942908ba4ce41148225096643b406080bf24761b1448e86c7126a397c4db90190d62247ca0494292ce20de422e845b20f6097ca6a82529f3343ec862891b0b3248ec362891d0d8e24d472f89b7203248ac84991cd12726124a1486b1123e59c41bc845d08b6456cb8591250c5618c430e907b04be24bc89d97c521da4e6c7cc803500660794b319339044a24a498b96b72b0a451478857c584be41ec84981590446475490c97c5096241f40e6914502f259ec8e84f998d8a247449a8e5f136e40648e689390c621874892892f227648ec915984906f21ac4b8590f321da472401a93ad240624a498b8e791f325bf4bf092a6a4771b1448e86c7126a397c4db90192456424c8e689390d62247ca049849285259c41bc845d08b6456c862891b040207fc10e821f1f523eb41ca8fcb247600d401596cb12522464b3f861d224a4a9c318939b04be24bc90c8f8322761fec98b90a511a2570492f9032a47743b40659125200659fa80cd849285243ec358891f0d8a247449a8e5f136e59c422e845b22b6431448d90c7091a108c4949019247607fca7584b1293e4fdc8f095d720f2246449583a3218e247c83d825f029244f402f982103ae478c0f281eb02f63f7cbdd51e1884624a4863891f03fe53aca4f93f7096241ec12f91e102fe07940f5817b039a5eec0589663015a4ce4b73905328c64ef449594b91d360edc819549f83fe3d2ca4f907b04be48648f0c1d323c2449448c85992cfd4066c24893506f2397c4db86b1123e5c2c80c91c92da6598c8658ecf1e024eb2767ce7923093c0680c91c92da6432c358891f2cc624d4362891d125e397c4db967106f2116c7808feb01824612780d4290d62247c80c91c92da6432c1438f00ada724d472f848d309250a4358891f0d8e1b1448e89b72ce20de422d970b2f7605ec0bb817d23aa032473c93ad293e097cb6950cb8d62247ca14901905120a1c8e48935218a1b1c362891d1cbe26dc22d845d2ce2612424690cb1272108c49490c72e1602c499c82212c2e3b3c1db83bd1fe63eb47df933b20f6097cacb93b72d764c9ca7b81cd03d638fab5dc92f1e9643f4b5d80331c7d4cee49790c70cf24eb473c9181234a4cec8184ff3a8521b1c49a8e5f08ba1ac448f93390966598c80c91c9218a1b1448e89b708b659c4c24848d219624bc49c907b04be11048e89387277a22d442891c2a03324d435886c5123a397c22d845d123e50a4246917120324ce40af91d509663c04b0b81a504be094a780d429126a397c22e86b1123e4ce4b3180b1136e0de47809185285224d472f845d0d62247c99c84b30d8a24744db967108b604ac829907b08824ef2780c3791e0203a48c290751d364daa865c92f218e0de448f891b09560a2c86580b12cc602a4056933923ba3fcc27e8851211e40640bd817702be475477a8f011df6113407491b120ea46041f891a51cb60742847c37903fe53ac2278f01089a03a483a9184a197247c14584ab125e431cbdd944722e205ec0bb817d0402032406591dd1cf2400c86584fd10a23bec847825f20f9423e8d2908f2b8240cac24d429126a397c22e89b70d62247cc24848d125e243c49c84ab051641b47f991dd267208048b85849926a397c4db9849125d3e5e12f97c4a85350a47cb8913125d3e5e7cb8e5f2852132c26784cd0986248487d86b1123e1b1448e8935136e59c41bc845b22b6431448d962f023a24bcc0f88db106a5b5c49595bd1e961c248b189190b324d9494b94012e8a072c0e786ab091a565c0bb940703523c2c3479357227202c4b9855bd925e3e5c49086c7126a)) (q (ReplayFast.packedGroup 6 0xde448f84770a0a23ccb38916f275a41eca8c54599e964eb4479974ca0d72474b9a974d1e9623cc9d64fd99be63f649ea906b1c165164982558ba1d65174a968abd15de246c56b939f22a23fb480185932d9643d448c979d286a3f0c0a491a72f4e562c9a69635125232d41658cdd2b9a3ea4bd08fcf294e48bc7f1962b2f023f647f0900527aa35dc6ba906b24d2382c7ee9304ab073fe4a2e974f15de2af4a9693d72fbe2d6c5b98b932eba2fdc9358b8d20ba2fcc97592f72222444c97d911b2ef22fbc99192f92efa32bc9e4891b1dde5dbc65596992b0a560ca149480a01b5c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49acb569475171a41745f992eb25ee444449a892d06f235cc72f8e07126e444c97d911b123637cc8ad86a10d4a220cadd9365273e24e4ba6892f1ff2403461491072efa32bc9e4958323d64ba4b2785712a0a592c48c8b9d1f465de46738bef26464c74bb796651e9643f4b9a97492d1a057c0b19761218e24a4a06877922663582b32c91d126a0de4a2e952d16d62af462f93ad28c623b4b32919d01365422974ce5f126e24d487d86b1123e1b1c49695bb12725c2c62f90c512362bbc5f38c010d8a24745b58d7306f25ab4a3a88830d4a4d949cf8e071be6456cba6892f201a560c8f588b328ba5d3c55e952d27ae5f7c5ad8b7317265d745fb926b171a41745f992eb25ee444461491072efa5a647fc8881125633a49748b9d2ef22fbc991931d2ede32ac8758ce126323e8c48c85651d9a110caed84472d6a3efc0a1913b256e60e49069076a56f5c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49ac5c6905d17e64bac97b91111852441cbbe96992ef22fbc991931d2ede32ac8758ce122264bec88d8caf27924b846b9891b126a3d2c33990a9125232d495b95031ac216d456a958e9d9b5c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c996ad28ea2e3482e8bf325d6397c3528937110624d449695bb125e403461491072efa24e448d8d7306f24d949cf8e071be65d34ac191eb12564ba45ce977917de4c8c98e976f195622ccbae8bf724d64bdc888911325f6446c65793c92d323fe47669429298260547d58ad52f0e3caca1e4fa3925e24b4362891d0d62247c49a970b005605247d193ad1e9643f4b9a95db20a306940e84fa38d8a247449a87091f454ba649786792ab24eb448c8fa391da3e8a766c92b1cbe24dc49a90fb0d62247c363892d2b7624e4b858c5f218a246c5778be718021b1448e8b6b1ae60de4b56947511061a949b2939f1c0e37cc8ad974d125e4034ac191eb116630a47fc945d157a54b49eb97df16b62dcc5c6839d2fea24a465a8ecd256e0b2c9a9c09b26a54adeba78aef27ae5f7c5ad8b7317265d745fb926b20ba2fcc97592f72222444c97d911b1852441cbbe8caf27925a64970891b123255645ce977917de4c8c777976f19565e1c87597a719c24adca814ecd925a3fe4bfa8cb512523a84674970b18be43ec3588c0117ce1b145b5891d123e5174ba790c515de1b1c55e952d27ae5f7c5ad8b7317265d745fb926b171a41745f992eb25ee4444883977d2d323c54497893506f235cc48d8d5f1ac250d4c2487d511e23b342da8f2b12324b649d68b9d15aa159497292e90ce65de45f8905126364954ac7976f19524c648758ce0ab075174ba78abd2a5a4f5cbef8b5b16e62e4cbae8bf724d62e3482e8bf325d64bdc888911325f6446c61491072efa32bc9e4969925c23fe4ac2866710662e74674977917de4c8c777976f195643ac6709319285251fc56a8fed2f3a5e9cb1a958319ba357c6b09815286a5e841de8f2b260635ec97798492fea5e0496c8cb52f8d6126495839d005647641ee9160a85343ac67092e11ea63d447e194352f0e5e9cbce8fed2c0a5fd44948cb52a055fd6495839d06560af48cf500d92724e7c49b95a50db61b9480656ad926a24b472f89370d62247c862970b124224bc6e396f10d4a220cad295bb12721bd445a900da01a5ab4b3055bb86f21414add56f1ae16317c87d86b118022f9c3628b6b123a247ca2e974f218a2bbc3638abd2a5a4f5cbef8b5b16e62e4cbae8bf724d6309c86a911122264bec88d891b124254ec7f6979d223241745f992eb220e5df465793c9126a24b41bc8d731cbe381c49b8df3271e46e47609491105a2e746748939246a5de423b850522064f545f796f122d645bc9918929196a47fcbfc903d2fea57acb874eab930e0742875ccc519865abc65257b7923e02a4bdb58259b8e5d34bfc88f7304954663319585123e0a2c49a84771e96246c9b2939f1ff21b940e891252cfe5cfc9da951902ee43ac75585051259397e49689351cbe117422d89b722b643ec362891d0d8e1ac448f90c512360de4b389429309240648e6922b28124c5c7a587110e125594a7b93992242449410e822923aa032c80186ab200612c449c907b04be47d47cb82530dc61b84731920322823ea48419530a9ef247c22d95651e96424c49c837908ba26dc8ad891d00565b2c48c94f727364ffc10e96e70c5618c430e97c5227624bab73c02b123200d449496cb0d56) (q (ReplayFast.packedGroup 6 0x5ab449a83791d42493448c9209125258441ce971d196a381c6f9974d1f8239e495887110e1617e42fa953b27625aac91e927d218e107c20c94a5214a41ecae0919f1d66031c0c29630a7635d3c9eb97df16b62dcc5c9975d17ee49ac5c6905d17e64bac97b91112ef22fbc99192f92efa5a6465590eb19c24c6488992fb22364f349708919109e213489d9501276244148d496350abe3374a6490c8ade3431448d86c5123a5ab4358891f0d8e24d449683792fd23a849268fc11cf24ac43858e5f126e2484b78915b0d421a6c44095bb241224e44978929116a5a5cb1085cb24fa46a4a2596aaafd35ab438590fb0d8e24d449683791ae6397c70389370d8a2dac48e86b11802247c5f390c515de246c6f9970b18be5fa4c0a978b12425bc434d88812b7624e4497974d2d4e22d4b4b883324fa3f0cb55912b250a2e0abc5c92d2fd26054b568711218a246c2fc85f51cf243ec363893506f235cc72f8e07126e5c2c62f8be70d8a2dac48e86b1123e5174ba78aef157a54b49eb97df16b62dcc5c9975d17ee444c600926b25f6446c6f99475171a41745f992eb25ee4444bc5915b0d422204add9209127224bcba68929196a4f34a3191eb2cbe208c41a892b19d22e74bbc8bef26464be4777977d2ede5a6465597872fba503497090eb249a4ce4670962d019232fc0198027194a5c04af596771f5e05f4a8093f52f51518e5f3945d2e9e2af4a9693d72fbe2d6c5b98b932eba2fdc9359475171a41745f992eb25ee444488992fb223632d49e68929125e22048ad8935231a232445a919d307230a442788511092441cbbe969925c2518c9fa96051fda5e74932905b17de4c8c98e976f19565e1c87597a719c22e74b9e90990ac619a2a31cfbf17ce5174ba78abd2a5a4f5cbef8b5b16e62e4cbae8bf724d651d45c6905d17e64bac97b911122264bec88d93cd083e1064a3194eb20f624ac6748443277a537417d9257249a5e7aaa3cbe728ba5d3c9eb97df16b62dcc5c9975d17ee49ac5c6905d17e64bac97b911122264bec88d93cd22b624d4a70969528c653acb02892b19d23fb4a6e9012af171b145b5891d0d62247ca2e90c515de1b1c55e952d27ae5f7c5ad8b7328ea2e34b5687111cf224d44968e5f126e4794bc5918d2a8e3edca6891a6afd343143638935125a1b1448e96ad1cf21c4472f893716d61ac448f945d15de2af4a9693d72fbe2d6c5b9888323ca4634b7894752f162e347db94d12a8e469aac8d4db1f52398c1009590a34f5c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9905d17e64bac61491072efa5d745fb926b25ee444449a892d06f235cc72f8e071be624bcba691b91d822e746749779292e469aaa3c935125a24dc8c68fb706f2247c23b828b0a0a23bc497916b1d82431c49590a52a8e5fa48b44fb786f2247c49c84770516141483683b923ba45a68b494daade324bc6e396f0af1724bcb858c5f21f61ac46008be70d8a2dac48e891f28ba5d3c8628aef0d8e2af4a9693d72fbe2d6c5b98b932eba2fdc9359475171a41745f992eb25ee44446678cd11cbe24dc8f2918d2d5a39e449a892d06f235cc703911325f6446c48d8df323723b045ce892b2ef2529c17c830517de4ce4a6d932301924be477780350066009cbbe976f196a5a6465593cd2f165344b80967723623edc0728e6315ae4d8c8064fb7ab223edc10083c11f515c0614382892a2140366b9892d2942551cbc3974cad5b43ec3638935125a0de46b98e5f1c0e24dcb858c5f17ce1b145b5891d0d62247ca2e974f218a2bbc55e952d27ae5f7c5ad8b7317265d745fb9113180249ac97d911b123637ccb569475171a41745f992eb25ee4444806938f23ca5c04ac2918d125e46e4760882d173a24ac674977917de4c8c97c8eef2efa5dbc657969919564f24bc594d11166560c7a78fc10b3e4d949cf92972a323c54ba691a719a2333ca6e94a705f20c1499c93f12f0e5e9cbce8fed15aa039496c96050056476423f812b23625eea96ccfed15aa3fa448f89191cda4b64a80847f0a4e3ebcb3f8fc922e2565c120823903994fc66af8d6129421f4c3ea80e727e240b28d3d699195643ac670931928ba5d3c55e952d27ae5f7c5ad8b7317265d745fb911324d64bec88d8caf27924b8466d97a1281a4c0c6af8d61294235ec1e191a725de39b4bc0979d19ae5e9cb1a55839cbe24dc87d900d23ca1ac4362891d1c0e24b46b986c7126a0de4b56970b18be30045f38b6b123e5174ba790c515de2af4a9693d72fbe2d6c5b98b932eba2fdc9359475171a41745f992eb25ee44449c79585125e3b048dc8b9d2ef22fbc99192f92efa246c777976f22264bec88d8caf27925e2c45994d119565a644958df32b064d942cc96cb21ea24640a4805f28525164828906aaf17247c6f98935127248d423b828b0a0a440c9ea8dc722d645bcbc594eb23aa5ef2ac1cff91cbe403449a90c521f61b14363892d271e24bc7608ce92e16317c3588c0117ce2dac48e891f28ba5d3c5778abd2a5a4f5cbef8b5b16e62e4cbae8bf724d65ab4a3a8b8d20ba2fcc97592f7222246e45ce977917de4c8c97c977d2d32246c777976f195643ac6709319125624dc8f2918d06f235cc7038df329a222cca1295832b161744ba69519926a) (ReplayFast.packedGroup 6 0x4486ba48919123a247c8be8edd126e24b41bc94e1125643c4890939b006a449449486ab2e3a48a4490907b2cfe40848c1945526aa40cc722935101823a74879828720e9460e48f8289015a43caa2ac92128aa0a1ca5c5021925257d47589021236b46d481354559dc652e499594551e06488c0e29182a97324ac194973129720c048aa56059dd61b14358891f0d8e3b7449a892d06f245ac9d2891d2ce2397c49b90c512365fa4b7887bd125607944c196051d6a3ac475c926f2d2602b4060821f2a5e0ca4b9894b922aa0c047258e51285d5a4e3638935125a0de48b593a52c0a3ad4b4989291cbe24dc862891b0d8a1ac448f891d2fd25bc44978eb924de00ac48c971d2d963ac40f28f4b1dd63b74849977312725384b3887bd21e25c2c0668e79275a59848e491b3124243cc7d6967f1f964a9c30e88490ff660e485288cf2b8247bc8198e4528213ae611481790195581687d86c5123a260c7a58eeb0d62247c3638935125a0de4bb98939281245ac9d290c51236397c49b97e92de224bc3de892b21e25c2c813960508e232d49f09471006a0cac8ac8eb922fe39e4a65926f1ce6399c73196612366088c8ea97472d724ed476c81bd1e0e4c7a775c935125a0de49d28e5f126e431448d86b1123e1b1448e97e92de21ef449590f108c63ba477581eb2c0a32d401a832b1d4649bab02d0fb0d8a24740f581e51e965c2c62f86b118022f9c5b5891f28ba5d3c8628aef0d8e2af4a9693d72fbe2d6c5b98b932eba2fdc935891b281258147f6979d223241745f992eb25ee444472f8937126a24b41bc97e92de21eecc0a8edd1c0e37ccbb9974d127224bc3de8ce9125635cc88992fb22364f34b3b8e79023a5984a888921185251d492b4edd923a009c0b1926eacef5c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49ac48d94092c0a3fb4bce911920ba2fcc97592f72222444c97d911b279a07ac72f8937126a24b41bc97e92de21eecc0a916b2126381c6f997732e9a24e43de8ce9125643c46b991852c464c1c4908c2928ea495ca538e61004e05e4b8096769dd75c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49ac48d9409126a24b41bc93a508c658147f6979d223241745f992eb25ee444472f89372fd25bc43dd98151dd23bac76e8edb22d6424c7038df32ee65d3449c892f0f7a33a449590f11ae6444c97d911b2f7258a4a13939b006632d40af8229044608749e68ea30652393c8c29623260e2484614947524ae333ca5383112b22590c41a8eab2b59393e495811d018a41d4a5c915505fa393c72593be9d4724b49aa90331c8a4d4408e8e9d23615fa6489892eade35bc4bf48ea32d5a1c4473c86c7126a24b41bc8e5f126e1b1448e86b1123e24bc9d8847705161414add916b2ce23f34954916f271e46e476090c720f624a47568eb52b0a24acb638ecf200e031cbd9904b06520f24852817d030a591c22b932aa76324bcb858c5f21f61ac46008be70d8a2dac48e891f28ba5d3c8628aef0d8e2af4a9693d72fbe2d6c5b98b932eba2fdc93596f128ea2e3482e8bf325d64bdc888891b2d5a24d449683792fd23a849268fc11cf235cc72f8e07126e444c97d911b1be624e4ba693b122b63ad48f291b91d825344a7388b3173a33a46148929196a5de488393cd17de5df49919699263a4b84bb78cab21d640ec6709502a763397c7038df32e9a24e4497970b18be43ec3588c0117ce1b145b5891d123e5174ba790c515de1b1c55e952d27ae5f7c5ad8b7317265d745fb926b2de251d45c6905d17e64bac97b911112365ab449a892d06f25fa4750924d12323f0473c92b10e2235cc49b911325f6446c9048929196a58449e6839d276222cc45a8c29220e5df4b4c92e12f4e3fb4bce926520b62fbc991931d2ede32ac8758ce12a065484972930b264260ccb1a8b9d24d960ce48c971d125a24d43158835306656fc2b59550af4f5c2c62f90fb0d6230045f386c516d6247448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee49ac82e8bf325d64bdc888911325f6446c9e691072efa5a6497089191236397c49b971d126a24b41bc8e7925621c446b98ad715aa172c2da947f2b9a32a46618ce12a065dbc98e932317de5de45ce862b106a60cc8d4d5bf2aa355448d453b1ae16317c87d86b118022f9c3628b6b123a247ca2e974f218a2bbc3638abd2a5a4f5cbef8b5b16e62e4cbae8bf724d65bc4a3a8b8d20ba2fcc97592f72222444c97d911b2d5a482465a93cd1252397c7038df32e9a24e4497891b126a24b41bc97e91d4249347e08d73126e47acb2f883519d22e74bbc8bef26464be4777977d2ede5a6465592e121d633849d88c29207650d4a819787281a5e9c668979d1ee63dba81dd74f27ae5f7c5ad8b7317265d745fb926b171a41745f992eb25ee4444bbc8bef26464be4bbe9699195643ac670931922264bec88d93cd25c2548481d8ad5220a4b7cb1a8cdd21914ec6b858c5f218a246c57790fb17ce1ac460086c7157a1b145b5891f2a5a2474a2e892f1cbe24dc8f58835173a4f5cbef8b5b16e65bc4a3a8b8d2ef22fbc9918eef2ede24e4b2f8ce923ca1a84ac2892d2fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x444c600926b25f6446c8ff8b8d20ba2fcc97592f722224f3449490c71236397c49b892d06f25fa4b78892f0f7a33a449587bb1ae6381c6f98f4b030a465cb2189392e9a46cca758fcb29ba3dec9f28f7f22c2445cc1088d5173a5db46af8d61286a0f741de859326b2476448c5161ae16317c49a90c512362bbc87d86b118021b1c55e86c5123a2dac48f952d28ba397c49b892d1ae60de4bf496f11dd63d2c8cb96431272381c6f9974d236653ac7e587bd125653745f390c723fe108c65a8f7b27ca3dfc906974f27ae5f7c5ad8b7317265d745fb911324d64bec88d8b8d20ba2fcc97592f722224f344978ce921e256bc739966111da23d46148d612eda495c5ce979d2d8207047f4954722c25402906c423196a2f9cba793d72fbe2d6c5b98b932eba2fdc889926b25f6446c8ff8b8d20ba2fcc97592f722224f3449490c7125e1ef4674892b0f7643c490690a511aa20d4ae08b9d2eda6054a1a859326b25d2c48c53e598be5d3c9eb97df16b62dcc5c9975d17ee444c93592fb22362e3482e8bf325d64bdc88893cd125e1ef4674892b0f7643c4a77913b1f5e2e7485293e52ef25db4ae08e7917de6054a1a9661264630a4777976f20765d2e02f91609ef7108c494892f126e1ef44958f7b2e9546ceb2189391e961b1448e89351dd6108c49490c51236397c49b892d2fd25bc449787bd12563efc8d9974b905a3d94906917d1ce546ce7df8e5f1c0e37cc862891b21f61b14358891f0d8e24dc48e8935125a0de4bf496f12c865d3449c8eeb02f607940bf8f4b084632d4b858c5f17ce2daca2e974f15de2af4a9693d72fbe2d6c5b98b932eba2fdc8898c0124d64bec88d91ff171a41745f992eb25ee44449e6841f218e59c43de892b1f6a24bc67487bb1ae653bc89d8b9d214a5de4ae095b917de56bc739811d264659848d992f91dde248461480b12efa5dbc83d81ff2fce4edca1a9751001a40eab21d1970d8a2474775817b1e9624d42118929083e431c358891f0d8e24b4b3890c51236397c49b83792fd25bc449787bd21e25c2cb21974b1f5a5bac7df938b22764294ae0963920665984278892103fe5cfaba5d70b18be43ec3588c0117ce1b145b5891d123e5174ba790c515de1b1c55e952d27ae5f7c5ad8b73172624d477591ff171a41745f992eb1cbe24dc49683792fd2246cb78892f1e9656ecb21974b173a5de45f7932325f25df4777976f195643acbae8bf724d64bdc8889699284a440c8cb817b02fe108c65a911325f6446c9e68929083e59c43de8ce912561edc3dd90f11ae6381c7e594dd2eda3f6466f8cdb26325e84b1593131af658046bb8fe12f02335c65f8ca52bd6573487a8fab1f7a4d649c589191f5e017c34886ab1e6a3ce4a42903f0516435c882973f047a2b52ba5c937106a5b04477920cac8743ec363892d2d3624d4358891f1cbe24dcadd910308ee3d2c362891d1dd6108c65a970b18be2f9c5b5945d2e9e43145778abd2a5a4f5cbef8b5b16e62e4cbae8bf72226300493592fb223647fc5c6905d17e64bac97b9111279a24a420f90c712360de4bf496f11b8e1ef4674892b1ae6381c6f9923527aa590ca4694eb207a42bea6e976d173a555c72e90aeaedb5d3c9eb97df16b62dcc5c9975d17ee49ac82e8bf325d64bdc888977917de4c8c97c8eef2ed9590e72f8e071be648d49ea90fb0d8e24b4b4d91030d62247c49a8477232e3d2c362891d1dd6108c65a970b18be2f9c5b5945d2e9e43145778abd2a5a4f5cbef8b5b16e62e4cbae8bf72226300493592fb223647fc5c6905d17e64bac97b9111279a24a420f9671123624dc1bc97e92de2371c49787bd21e235cc7df8ee32dd64e2cbfc903d2c86208c41a8faf173a57acbbc8cad17de331c99192e125f23bbcbbe976f2e95590e7a591172c8639cc8e49178a717431c497892b125a20b4b8e8f6527162464819805f309247728cbceeb21f61b1448e818502fe3d2c49a8423196a5c2c62f8be716d61ac448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee444c600926b25f6446c8ff8b8d20ba2fcc97592f722224f34494841f218e24b4b38891b1cbe24dcbf496f11b8e24bc3de892b21e235cc7038df32b0a257c22181c3232e48347d68b9d206639cc7df977923922fbc99192f91dde5df4bb7917d12724b3c23b969b1d6a3ac4b21934d2e3a45e28bec93711da60e444090849dd71ac448f86c5123a24b4b388e5f126e431448d893506f25fa4b7887bd12563ed44979773274a45ac49c8eeb2b0a3b9c22195db22fa3eb49378f4b1f7e00d401589292d1e24627dac033025607ac02d832d1f693baeb858c5f21f61ac46008be70d8a2dac48e891f28ba5d3c8628aef0d8e2af4a9693d72fbe2d6c5b98b932eba2fdc935892d1dd65e3c5c6905d17e64bac97b91111dba24d41bc916b2126397c7038df3123624dcbf496f12ee65d3449c9409274a59c449787bd19d224ac3dd90f11ae6444c97d911b2c0a5d248be891929ba1664890815f0452409c1958cb520424f34a5c8e53023a5d448c280cd079a3ad49838e6d1852404a813c91f043a088c1148ee3212624e449b891b0f7a24ac3dd90f1125a0de448e95af26aa40cc751811d1d62408481396232d8642a423893071db24f849f1892122fe41ec7548e63079e5ae417b81c5263d) (ReplayFast.packedGroup 6 0x5d3c5c9975d17ee444c93592fb223641745f992eb25ee44449e692f92efa5a649708cab21d61edc67089291272540c3de8ce926321a0c339841f2ce224ac7da8feb29ba5db466d8d5f1ac25e843ea83cd078e4c0c6bd92ef2f02335cb1a8cbf194a49547d985b123622b5c87e9105029254828cbce5f126e431448d90fb0d62247c362891d0d8e24d449683792fd25bc43de8ce92e16317c6008be716d65174ba78aef157a54b49eb97df16b62dcc5c9975d17ee49ac77591ff171a41745f992eb25ee44444978f7b0cf22e74bbc8bef26464be4bbe96991dde5dbc65590eb19c24c643848711232e108c494841f2ce2371c49590f11c0e37cc23b95bb2d364abc7d2903d1fb24f5491a9827123200ac0a4805f2e6a42f480b97170886057c0b1950d065241d49105827925e462449691030cf232d4494893712361ef4674892b0f6e1eec6b9891f0b32609c7f594dd19b65e849898d7b2c0235dc7f0978119ae32fc65295eb2b9a4d647d5582792361664863892f126e1ef449587bb21e2247c013817d0302609c912908510ca21647ad8f29051641ecbdd81d10182015ca979185244213bc9955827919e22d447793af1242609cadc4fa5926a43ec358891f0d8e397c49b892d2b76440cb858c5f18022f9c3628b6b123a5174ba790c515de2af4a9693d72fbe2d6c5b98b932eba2fdc9358eeb23fe2e3482e8bf325d64bdc888891b2fd25bc44978f7b0cf22e74bbc8bef26464be4bbe96991dde5dbc65590eb19c2108c65a911325f6446c9e692e11252107cb3887bd19d224ac3db87bb1ae65db4b168cd129ba32fc7f58ca500565b2caf595cd12323eac9ac8fa5230d3dee8cb90fb0d8a247449a8eeb084624a420f90c512361ac448f86c71cbe24dc49683792fd25bc46e3892f0f7a33a44958d731c0e5174a968b6b157a30045f38aef1be65c2c7bd8939246a11dc88195bb2d364f54957903d215e050c7df90fb0d8a2474358891f2e1624d4862891b15de2f9c60086c7157a2daca96945d1cbe35cc4968379126e5fa4b7887bd125633a47758f7b127211dc88195bb2d36381c6f9923527aa371c497841f084624a48cb92af207a42bc0ac9557196a47fc8638c5f202e00ac48c90212392449cb9f91a3018207fcaeb91771242309c5ce8f9f214a54ecb878faf1f1e3272810d0fb1cbe24dc862891b0d62247c362891d0d8e24d449683792fd25bc43de892b1ef624e4b4d8eeb083e108c8cb970b15de2f9c6008abd16d654b4a2e8d7319d211dc88195bb1c0e37cc91a93d51b8e24bc49492af207a42bc0ac901700564084b388ee32dd632d462f974f27ae5f7c5ad8b7317265d745fb911324d64bec88d91ff171a41745f992eb25ee44449e690c71f6a43c49d68e731cf2397488b832927f22e7446780cd2eda3a9c1888ccea15f108c65a8c5f2e9e4f5cbef8b5b16e62e4cbae8bf7222649ac97d911b23fe2e3482e8bf325d64bdc88893cd1252107c8638937215e53aaaabc93908ee24bc3de892b21e22474b8e8f65123239cc015814900be4724b9a90bd2aae5c5a957c91d291a5fe40ac81432e3a4abc80b4f7ba32e1b1448e89351dd6107c86386b1123e24b4b3890c51236397c49b83792fd25bc44978e071be65c2c7bd8f8122764294ae095b92b5e39ccb3091c9124260e4ba684772066511c8ea959725765cfac1cd0fb0d8a247449a8eeb084632d4b858c5f0d6230045f38b6b123e5174ba790c515de1b1c55e952d27ae5f7c5ad8b7317265d745fb926b23fe2e3482e8bf325d64bdc88889291f02246c72f892d126e0de4bf496f11ef624bcc1c88231f5e57ac6568cc7218e53bc5ce977917de4c8c97c977d19523bbcbb790eb19c2444c97d911b279a4b8489d90a52b8256bcb308c292b0a465c20f96710f7a33a449587b70f7635cc9f2950329ba40ec7d6802b21793e0649a90c5123643ec36386c5123a397c49686b1123e24dc1bc97e92de23bac7bd8423196a5c2c62f8be716d65174ba78aef157a54b49eb97df16b62dcc5c9975d17ee444c600926b25f6446c8ff8b8d20ba2fcc97592f722224f3449787bd19d224ac8788d731c0e37cc7bf8f811f7e53ac22194dd284a56bc7399661124230a4819974d241a23b447a8d612eda495c5ce979d2d823fa4aa3974b2a0140ce358891f0d8e1b1448e892d2ce224d4775841f20f647241bc8e5f126e5fa4b7890f126aa047481990c512361ef44958443232e3ed423b95bb2d3646dc1e283bf09c613bcbdb96091f524ef475883011d465ff48d7911f224a4aeaa12c7bd125624d47df94eb29ba3e047bf892f284a317c5f3945d2e9e2af4a9693d72fbe2d6c5b98b932eba2fdc93591ff171a41745f992eb25ee44442118cb51252107c8638ce90f6e1eec878892d06f25fa46b98df32b82445cc1090a511aa2e74bbc8bef26464be4777977d2ede5a646558cdf2632590c7ec974d304a440c9d6962b1cf21734a058ad7249a5f6ab21cc5f17ce5174ba78abd2a5a4f5cbef8b5b16e62e4cbae8bf724d641745f992eb25ee4444bbc8bef26464be4bbe969919be3bbcbb78cab21d6444c97d911b279a4f3cbb695031abe35842c9935911ea0ef448c924d2759465e87d86c5123a24d47758423196a5c2c62f8be716d61ac448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee)) (q (ReplayFast.packedGroup 6 0x41745f992eb25ee4444b658eef1d7624a465b842306564f3476e926f201e450cc0d816502b2057c15f98151f5a5444c0c94b71852495cbce8fe91cda5484a5f54b7a18a246c87d86c50d62247c3638e5f126e247449a892d06f25fa4b78892f2e16317c5778be718022af45b5952d28ba35cc3de8ce922325d3c9eb97df16b62dcc5c9975d17ee49ac82e8bf325d64bdc888911325f6446c75d8cb7279a381c6f98eeb0a0a5d343dd96cb125624a4211981b302a3ed476e8eef24de057ca88976d173a20d433c8939296e59848ad92089d775c2c62f8935218a246c57790fb17ce1ac460086c7157a1b1448e8b6b123e54b4a2e8e5f126e24b46b983792fd25bc44978eeb1c0e37cc282974d2d965d3c9eb97df16b62dcc5c9975d17ee49ac88c905d17e64bac97b911112721ef4674892b0f6e1eec88992fb22363aec80185930d4a166434c85d321ea032ca1a96a112322b5cae694750292017c7f68cad2b124d34bce93c9196a4ce4a53976d24ae2e746148835296d3aee87d86c70d62247c496893506f25c2c62f90c512362bbc5f38c01157a1b1448e8b6b2a5a517472f89371ae65fa4b78892f1dd6381c6f985052e9a5b2c777974f27ae5f7c5ad8b7317265d745fb926b223241745f992eb25ee44443de892b1f6a33a43dd90f122264bec88d8ebb196a108c195954f1dba49bc656815f2bb64f248ac951124ea2e74bb698152ea20af4722527592325c7433c883524ea18ac8d44eef823a02b40644ebbae16317c49a90c512362bbc87d8be70d6230043638abd0d8a24745b5891f2a5a517472f8937125a35cc1bc97e92de224bc7758e071be61414ba696cb2e9e4f5cbef8b5b16e62e4cbae8bf724d6446482e8bf325d64bdc88889390f7a24ac7da8ce90f6e1eec88992fb22364f3475d8b9d2ef24be45f7977d26465a6477792e12ede32ac6618ce12a065e8cbdd903b233a476408e83df1abe5db4bf394dd03ca5cd28cecea1302a5f72bddc91d123e02c40b18edd09225eea75dd70b18be24d4862891b15de43ec5f386b118021b1c55e86c5123a2dac48f952d28ba397c49b892d1ae60de4bf496f1125e3bac7038df30a0a5d34b65974f27ae5f7c5ad8b731726446482e8bf325d624e43de8ce912561eec33c88351d764674427884d108a2124428908d2abe052402f95bf269a60548ca93ad2c494d36165809b26994eb648e8149125e19e449b97e9106a467462f8be716d65174ba793d72fbe2d6c5b98b932eba2fdc935911920ba2fcc97592f72222444c97d911b279a1ef4674892b126a17742eb865f275a598456b8b8522fa23b46148fed1f7e5b04bce915b24ae5374b9a81c3244d5896b128669170642e44908c2924a942e649b94b7110242e292acbe728ba5d3c55e952d27ae5f7c5ad8b7317265d745fb926b25ee444488992fb22364f34883977d2d324b8492a8f191e363c5c56b8cd1207e4b8a8cad0fb0d8a247449a90c51236397c49b892d0d62247c36383792fd25bc44978eeb0a0a24e4b8586791d7620d48ce884f109a2114424908d2abe052462f8aef17ce300455e8b6b2a5a51746b98e071be65d34b6587bb0bf215a43be93ad2cc24654b12903121be4724476892129824e64b6081bf22b660349dd55bf926a431448d90fb1cbe24dc49686c50d62247c363891d06f25fa4b78892f1dd6141449c970b0cf23aec41a919d109e21344228849211a557c4288c5f18022f9c5b5945d2e9e2bbc55e952d27ae5f7c5ad8b7317265d745fb926b223241745f992eb25ee444488992fb22364f346b98e071be65d34b6587bd19d224ac3dd90f12e3a15acadf86690c963d0c7a090b92bae2484614915b220e5df4b4c92e1296214dc3969353302a49542fc9348a4ab3ed492a893d19523ec46618ce126324f446bd93132f42336c6688ccf294e5c0417c830523b25f0c83a54b18a8e52c2aafc83512325c74aaf856b2b7e151ca8f56cb8a0a1ef44958fb5006e00d401580272d9624a465a89192fde40eeba793d72fbe2d6c5b98b932eba2fdc889926b25f6446c88c905d17e64bac97b9111279a2464b8e89390f7a33a449587b70f765de497c8bef2efa4c8cb4c8eef25c25dbc6558cc319c24c64a8195212f4651d481d8c292a761bd445a92290b66441437896352f0e33748218d5f1ac25e847e787d5079a4c0caf58d7b25de5e0466b8cd12a223c6c7d38fb924aa4a9c7d7856529355e8e7a989210dea22d47975119a7ae5f7c5ad8b73171a4464a3a979d2f46248297cd10725f2309c99194752fa15e166568ca5198e5e12775d0c5123643ec36286b1123e1b1c72f8937123a24d4bf496f1125e1ef467487b70f7635cc703970b18be2f9c5b5945d2e9e2bbc55e952d27ae5f7c5ad8b7317265d745fb9113180249ac97d911b1be63bac21191ff125232d45c6905d17e64bac97b9111279a3dec38886730d0619e45ce977917de4c8c97c8eef2efa5dbcb4c8cab21d64b846709319232e24e4ba695031ea6164cb38802b1232548481d8c292a7651a4882855f2c6a5e1c66e90431abe35847e787d524a959c672f8e071be6431448d90fb0d8a1ac448f86c7126e247449a892d2fd25bc48cb974d1ae63bac2118cb50f765c2c62f8aef17ce300455e8b6b2a5a51744978f7b0cf22e749eb97df16b62dcc8ff8b8d2ef22fbc9918eef2ede) (q (ReplayFast.packedGroup 6 0x5704803941ea757466c4918267275624d44968127125a466c491851126dd3f468cd892310ee24d47e8851112593f467be8877126a466c4918fd124ba0484aa1525d92724974484892ea4bb24b4c20919b124621dc49a8fd1024e4db499a925d22b6583c497891d2c7e51ccae0900723f13f468cd8267124561068cd892330823f44288892c9fa3466c491892f04ce20cc4958823105a27847be98411fa24a8c7a581e9123a2724090953f2c16550c490893925de427492586ab242e1a2c4968929227654541bc954aa5df24bc8cd892304ce4a8c0f4891d0d96278446b952aa547466c491826702424dbac20c93529e624ba7e8d19b12463df40908fd12006610413395432a7e4db44978939124252a499a916513c224ac03186a50d32492c95155f3abe6583284ed19b124604849b781e92a561b2c48e549da93a427480b4fcfaf9e248a981c2650a1e433a82ed30d20ba2e74af18b8ca1f7371c4978f7f2bd6517c87d56478356591aaf2c92d0a0a5792821d1bf0d6a247a9cbcb7316ea2dac907979caecf1a34aae4f3584d604848ac5125ae1624e4283827d04c24db2a26c9112899479649b937b13c247929d5d4f3125d49f649181e904d24dd2a3dc8092c7e24d2bf4c511025a4566b85936cab631a3cad856d5925a0ddcb6a50e186f224b28ebc27d1efb3df409091d69efb3df449b891f21c224d43598ecb123a43d449150e18d6e247a8e3c779238e43844964f7da336248c7be893522b214444965159925a45648cd8923123e07a4359891ca2b3466c491812704ce4dba7bec6b7123d53cea79919b12453dde7bb8f7d2bb143ae65590eaa1eb07a489f50818c46246485293af1e965614840560f84ce583a8dec3a712593ca6794891a9e9f164c7a75799af3224dabb5cf4d2ed53cbe49b918d23c94a86090861f254224729e0d0b100755db688c976cabcb57949e0892ca0f706bc83d4f4f9e9e3cba779d0031de55b8eb718934a27b44f449b534da69a24629b9d3731269428e851892cab3f456cacf57a58d92397a8aed15d1259475e8eb8922a7af4f5cbd2576b9ea25daaa8ec6bd1cbd51c63698e5ea38f471c8af529f926a0df494f554da09e553475b5299825a4ac2bcbc92d025a5e5c490909b2e164de2bcbd7972e161adcaf3929926f2247c11d933528e2174c34c90f6a8e35e5c3de892b0d9e1b3448e94711252201c35b891f04fa24e499a87bb0f6e2444a8e91bd21e9547635b891f04fa24e499a892d0f7643c41bc88a1230a5c34a8e8f2f24815e0e0d69782a1eb3cbc7d554f3a33621dcab6812129e6099c9b754f383d21b3448e500786f2401abcbc91b0242246c43b956d2336099c9b781e90d9a2472845c92d025a0cac1bb952ea8e351c449655a1805202c4064556daada142449653778d9e3b2ca95556daada2484366891d03d2095484d8ecb26ee25fc496556d927255b448d8911116a4a34366891d125a143c28895a121165e5c878958503d253cc2cc90f512324564ba48929218e46f2a79d56d15de246ca9d93d92fbe24e43668b6b209e24b4287908b106a2e7488a8911231222d4a7995d916b62dcc5c9930d17f240dc48e81e92b0a568487885111be2381cba697972fd225fc6b9928d0d9e3b2c35b8abd18c2247c600952d24d63fb488c92fb2f3a5de488d8bf525d64bdc888947b125232d440391bd279a49f47d5868d2a5620d45ce956d15de246c55e8b6b12722444287918929e65764a9691192ef22474946892b1f6a07a42888df11c0e5d344bf8ce9053a098412a8be70d56309c9d58bef25f2449479a93232efa3c3489d97672d324e5c44495eb2ede4b8495291ef1952329487594ad197e3384bc28cdd2632357cbd09043079a4c0c7e78d7b26424bbc985978124e2335c932951117063a44be1547b923a24ac49686cf1f6a1adc600891f1d9631846b9837728f60cac01a92071dde0324b40826104aa2f9c6138bef25f24c8cbbe931d195e5dbc9e4919d26720af4bfa8e4526a2071474e94d2ad031adc48f8ecb26ee5a04a549125042657a4a15556d925a3f444bf850f0a1255b4490909b25961b3448e52cb84ce466c0f49376aadb244449c918904ce466c45a908b106a20b4ab686cd123a07a496591252bd250aca549376aed75daca3f891aa0f741ec0d990d29dd752a413a9282a9fb017402f891b2cd224aa786c823105a3ebaa44c92326de52249bb5603a08e580c78654f390e620b484255f3923a27049ae5439a87224d28fec12d123a24bc94d91fd2b822114af994f329f95e0e0d097829d0724b408e8e82a98b466c49b826b23ad4a8695094c4af9f1b5472f5577914e397a9c9c92304d2433a765c6c91cbd3b467688ecb23093dc6a548f7124fa24841399392a8f724b41bb947aa9135224288892ca913522435b8934a913456ca5489972fa6246c48f8273124224b42878511126e520c4978935266a5e643dd9085105a5224abb927caef72484a9b977b2f3a5f3ab78d6e517cd51fe56b947f15a95fa643a87bb23c943163648e5ea1f75e1481e57978f6e5e5a72fce5f1c0e24dcb858c5f21f62f9c3628b6b123a1ac448f945d2e9e431457786c7157a54b49eb97df16b62dcc5c9975d17ee444c600926b25f6446c48d8df3126a24b46b983792fd25bc43de87bb0f6e24ac674892f1f6a3bac282974d2232) (ReplayFast.packedGroup 6 0x3df47dd921712513eee7dd949501920bac172919e9f7702448cd96752672452c7dd847f281244e47788e3724b5475e1d3892ca38f04848e3891d2e1643d28e3c50d0242112449591c72b0a5be47be89211e6a475c49c94a904d65a2c365966d10122034a76892908ba13241be943922da48648498fbf125a506ca8a914d117e5332924d70b0a1a4924090960f1392247276bd19b075e42da924d24906f224b2924c12124922474b8590f4a49309ac28692491dae0484a1896f12b8246f49aa54319efa048428690c7101253b4a04845d0d9650c2b78d19b2de2457276bd19b07363b5a92dd25b27824f7c21456f1ade2117c22e845b1fea1434090826b2d165be47be8c271242565479a91d72952466c704892d2cea0e9c99c935523a241fc36586cd286203246f9970b281231849b7974d222e061cac04f31a00627140664ff58a1a0484135968b2df23df461389212b2a3cd48eb89392952466c704890d121e37cc630960f125a4574b3a974d074e3fd4798957b2de2474483f96fb2cda5606889812126aa461499c8b691ae624b4a96919b0d661b2c6008abd286245d4ac0914d0192583493193d71f86502475e900301ee3584a66935d22363a941738c9b1f2a40bc9e5889b27d64fa49f68f3f303a3e147c3927726863c4c78793c51e3a40aac0ecce9173a413c88a8bf724d6435488895352a6e60745c88b5b1f364c345b98cd117e65fb4b974f3f9e7e50dab7dc92d074e3df4090850d0d965bea924cf7d0a1a3cd48eb8939024209acac284491256471c924890d121e4dbcb07892d1e9624741d3966d230a431ca768ed3281211743659430a493143409084491256471c7be8f3523ae24e41359249123a5c2c87a5249ab0a5a2c924921b253624a493f880928723efc90c56f98a1a3cd40908273123e5c2c359960f12395656aca850d04d65be479a91d71272048449683a706f24d54ae0966d218e417c456965ca0bf24b4286812106f2417c135919b2cea5c2c0e1936ea0bf3df422e892d06f21434aca826b2df23cd48eb8939074e04849aa95c12cda5bec090850d04d65c2c365936f03d22472b7dd0c7125a0de4a188fbb2df6417aacac50d04d65be479a91d7127252a4090919b2b0a20e4aca8831104e24ac22e83b12472474cb85936f125a485c1bc8929230a59d495c96d90122022484d95b522962464a0e8f7f0ff618aca66942b11263e4c82f891f270216b47dd960d030a3e52b6cc50d125a0de441c892b0762048490b8929257209acaca845d23365614b3a96d923a648e422f915b1e6a52a4a3589290ff6475c49c94a902424a8448f82732672536c79180d125ae16b42d5802b258a4d1448c87291f2653c692094cca543274c35a92a10d5551ae41c892b104e20c4a19824328d5426e135850d107224ac1d891d32336561491c959508b6209c4188f3529524684a198fbf04e612c4259909b123e3eb48a586b306d211ec48e94f122d55b6680189c529b65b6448f92b12a15485e49683a3242d3fd61cf90b6a8a32424a2851b5a36a09a49e18f4b210a22d449c8ff52cb624727fad19b15de246ca9d93d92fbe46d41348ff506f214449c790f1230a421445a89390772400449793c31e9609848218abd1fda411c7f38df31c0e48d49ea8e832cd224aca97832d266632d44948ce91ae62f9c8898255184e371c92189192e3a5764bce8b7517264174bae8bf917e6442497e90d51cbe0ee492189192336246c94c910317ce3d2c2888c6126f246fc27682812246247c5ff8dbb0c8a575cab092eb207a2dac5ce94ad2a225fda821d7cf20854e961dc919b12364a6435592a72e1624648219242a7874f0c8da83790a224a6c86396f3274a45ac90f84cf210a461412a8921116a24e4273898b1d964de29e1d1b506f21444ae095b91c7a4d5490f84d125524f0cabb898b26f155de28895c106f24d548da95b909a255dc9c753c3932a139c49093c3127146d61bc851122b246d48ad92a921263afcae08e3d09ce42ec4669335123e5a4448e951d0d7e54aab48c5112aee07a49b750bb92720de428895c11c7a4d54adc9159295247ac85d839f1106588aaf9d5f326b93afe1bc8511236a5bccabb9472a36b14448ac8379125e466c48d91b512423afcb489489101a24a499988e7266a5962b48d5c12b7238f49aa938f11ce133445a969125513afe1bc8511123a3afcae095b923024d549c784cd27493afe48e91b5124214448ac94a906f2466c48d8ebf274a45ac90f909323fa1eec8c284e7127222d484290bb08ba588a8fec51122b24e3c4739335123e1ac487a4ebf8a22431c72f9472a36b14448ac837904e6247c8da965d30564aa48638ebf123a4604a8e9472a3030de4adc9181271d3afe2889159125e431c13a893904e6247c1bc94892b8256e471e9355271e239c75f839f098a0e54b7e9181116a3ea4494951d26de3d2c8fe8919232200b406896171cd641ec9c35489925e4a6c33e9472a36b14448ac8273123e466c8da951d291146d6288915904e6247c0f486b3123940968128ee92369466e8cd8923275607a448e98410d66247ac20c92d30823f448cd8923024e4eac497826729e624d4288936d23ae24e4ad98909295207a448e8f4b2a7e4cd44909085200e4ad490d90c728f649fc843905f08ba1a2caae8ef321ed401e4968511024e)))) (q (q (ReplayFast.packedGroup 6 0x5cb6b96919aacdf59bc8cd55d7abae466aad2d1c72b495266a4c919aaa7754ec8cd5533aa66466a793cf2723354b7e7d092dea45b48b48cd528da51a466a958d2b1233545468e391509e6f157c8cd51ad8aca466a9cfd1c7273d42fe85f919aa723471c9c856898ae2466a942c7bb23354d363db919aac7b1ef48cd54fd8ada466a8c4c56b233546162cf919aa667164c8cd4f358b32466a8a4c5d3233555862dc919aa6cf471c9b3536bab824daa94cc92d2532558275bc92d25325586496970b2336558448f8379025a3adc8a48511125e3cd449b81e9219e4de48df826129524cd449c91e52cbe242487893330f7656e44959085230a561441a882d231224640a4802b29fa58f49a692852d1146268cd893712722424842882d125247943dd90f1231224848d68f37254e44ec3fd95171eb63d3c92051ada33624dc49c8909210a47943dd86ab235a1a2ca0c95e7aa2e3c32ab0cfa1238e466c1bc812d1d6e2484a9d93d92fbe309c8a48511125e3cd4703893703d25584aa695e717ce1ad47658e770d0e444c55e8c6126f25574a5486b728ca2dac85494ad250637cc5b98929196a2e4c82e975d17f22fcc88492fd2236435488893cd2cd224244f08d73127248d4881827d27aa2ffc97591072efa3ed449596110f7a1de4afd891900565d248ba921d202e431c20f91ff249e026c6e38b8d230a523481e9497173a4c24316908d0cca19842d9949d2696482c7c69526a92f5de4a4b8ec2a91b466c494892b0ef224dc3de96111b765fe4a4684e51f123a14954933d204a3fe2761cfa122ea3b0c8fb91ce9f6b3e848cd8be72a764f64bef954d172641745f9827d17fe4bac883977d05020a0c8818d7322265d745fc910922364bf486a9111279a1ad455e868706f204b42888f35126e07a47da90a32a22139c27683b91b8e48ac8b78dbb2002490c8ff903d12322e34a3b8631173a5afcbb6977919d22fbc3de95fb26464e9498e976f21d643eab34d19b06f207a409694ad0d6e52a449086870a223cd449b96692f3224ac7da938f21e254bc8c291b5065239f4ac28835105a233c9ca8f372a4a0a04b2395e4a71f3e848cd8f352cd224ac7da8ce912425e640f490a9196a309c889953b27b25f7caa68b6b157a51945b98b932eba41745fc910922362fcc97e90d522224f3449486b71be624dc1bc812d295a1444703938f1e5e520ca489585106a20b45ff8939246a4bac881828305024f5488395112efa5a646e393cf123200acba4921d2c7a405c20f924f22ae3bd40d493852e625c1c76253cf99be4c649e7861d254e517caf58ca91986336cbd09313207a4c046b98d7aabcf452479a893703d20984b8594309d6f095428881e92e16433a8a4d14904aa14440f4970b219d45267d0919b124254ec9ec97df2292247caa68bff0a223adc1bc812d157a309c8ad892f1e6a381c49b81e92e16229ca3295e718c2433c9bc8df3208a4aa4b0e8261125232d46e3841f23fe2f9cb528b9111062204350869b0d66444c5fb96bf25062dac931926b29b22dcc88c911b21aa3fb482e91112f3a2fcc9e6905b25d62fbc88393232efa4c74b4c976f25c243ac670966709d611d427397f9246a4f5481e919b1ae6428c8c2892b2c2247dca8291cf1231599e8cd89372506248470389392e9a599c6b9901ca293466c1bc812d1242456c288892f1e6a24dc0f4970b114e579c9bc91bf25524cd449c90932cbe24248a4970d11062204a28892b108a4a5487b8f710fa2428aa28c9391102595c34594509d6f3adc35a891e9d6f3cd449b88771242456c28881e92e163adc8c69335116a4de449c915307b24cb275bd70b0a2207a475b812d26f13ade7d0919b22b6144479a893710ee411465a970b18c21ad46008c270d522f9c889926322362484a9d93d92fbe517475b8b5b0d962dac5b98b932eba41745fc926b21aa44449e68bf325d6441cbbe869b0b5224a46f98881110624bc70394a904fa3ca449c8f532b9a2424a1a8ca9257a330c5ce900323fe5d345c6977917de4c8c98e976f1ae65e12801c87722b6587279ad70b0a1a09a40f490cf125955668e39558a4cb440c496505baef2416c5ce95e324c950c649190cf2adb1444497956d12695be6a0c90a2a73b09948704f29a38e2484ad288cb1e513fe67fc939ca1cf0e7c23590e6a533466c1bc9298a1c3143c0969158ae4f24bc23e847724325c9c49c4f7d825a4562a62c809125d3b168ba921d1d8a46427d0d1c715dd466e48d91c7a38e466c49b892d0a1e3e828e3d1c7233624dca628ecb124607a4090936eac2b24b42879614a38f24748cd89370d9a24d47d091c7125d531613594c5124549261399158a9af1ad448f51d7acda57049aa50f5a4ae5d328e3c121238e5c2c87a51c78a1a466c8e3826b23ae439c22d915b29ae49247be8121123a5a2c87096f928623cd408590030122452c48c955d016611fc311927b0d6656c4365960d2e0a44e279ac26b024249248eb850d123a438479a8f7d04f2017402a805912324d6c92389290d965684bec535ba00616649ad543184d604848e3919b0a1a247487096752861452e8cd90e1021659d48a556f984d6048492491c723ae14348708f352df23df413c892b00c6042cb85936f03de466ca6b891d2006439c8ad89212aba1b3436586872b6224ac031845b1dae) (ReplayFast.packedGroup 6 0x964a9f4f779e6a3ddaaa0c92d22a65c2c096892f121a24e41349540a2a73b2c4914f759eea3b2c4914f75924209cc7ba825921c224b28f7d1ef12713dd67ba8935126e21dcbc1892ea3d724dc484883523d53dd67ba8eb71d96248a7bad32f25323dd44979153269a20d482a932f2e162484139891d23ca456cadd91eb04b254fc73c9559123224b448e932f2d2a24ac7e286cb28e156ee484892d1272431499651e5a3ca0964870892ca0ab244482a5153926e4cbc490825904e63df44964f7592425a544958fc51eda3dd48a995bb04b214349248e792ab24e7c48c89c528e224b2addcecb1245454e8a98ecb1245454e4968937116624e48a995bb118e0de49969783125d56ee4968937116624e4add97cea2a7248449b88b320fe3adc8a98f751eda5a54b1b8ee91dce24b4c0482552491602673c83dd07ae60249b35637a0fe24dc45989391d6e454c49096372c2e456caf684771eda5a544958fc51d3e080c10081ff2bae246449791b92f0624b48bd906f299e45ac8638eed1f5a3bec78191e32b820f74ba190969d3f41fc49b88b312723adc8a989212c6e3a7c145847704aa456491191671d223bd472682370252494ab0bc921051611dc107820b08ce1194911961722cd3ade288892cac2f585c75b51ef911221248f74f77a3123ddabc1c93712225f3a9bad70b04e609649ba4f77aac24e428cdc9352b36466a82ac87711cd4cd649b827d266a597c49c51c1805a470482a540d90ee5f3a89ac923226a4562bb6c92303d24de297cd1132ed64f64bef8b69209e44545fb910922363fb4823982b172641745f992fd21aa44449e48f551e9a499497592f92efa5db4a068b5316a23ddcbb78173263a580c5c2978317055a56b4a8ecb124609a49bb89350a1a4c2c924812d12594c2e765892326ee24d494c891d2d2a14341348fc512424c2c48c90bf1cf24db449690c52b361b2c8ba50bf926a14347a88f55217e3f147a6892d2b4a431409690e11e62566e1129192a6ef3b2cb4a93770d9a2472985cf511eaa42fcab094fca6ef248c0f4892326ee4e4c49654fda9fa3cd49c8522d923253f43988629240945ee49c827d22f54dde287892cad2b5a549bb922d12424c2c49a893722ca24bcacd890926054c2e49b88bb1ea23d5485f9165261548b612a82732fa63df44965377ae1624dc9bb8877126a4a6448e922d04aa1b2ca95522d926e248445d922d125d5a567658922a60724e4add892ca6174c2c49b5603923a2da4b01582b96e62dd45b4945d2f39541e2868934aa6757b49bd5835926e24bc41a8675121260d4a999506a24b24dc4849376aadb139c85157a5925e1aa4bd29377126e55b44888935224a4a64359891caf4b5e94c15891d03d24c0ac15d5c50d9a24d2b72cb731725571694c891d0d660984bd2812d2532247448f954112721b3448f95c52532247486296e50a1e4494954982b2d2a439aae2d7a51e964c0aa49c939125e24344848df31c1235cca4950e784c224dcb7290e72532247486295c51256531449786a92bba246493d8ea923d204b49ce92912dd947a6365891c9d5324dc7508ea923d20e54ac2972721ba59ccc1855dd925e24dc0a882170142023caee91e9072a561486e966d28264daa873c93703ea486487391e92f7d449648f9299123a44943519370a24b247c49786a926ee24240969124a6e34314b7294c525524cb449c929926e204b4981939d1e960894497890927863cecaf954c5a18e4314a6296e52dc551f679d947caa87248c8df898b2a8543163669198a16b04b4ae090b4a8e346441bc812d22e93ade77a8236af9f4ddc7658922a6ef4ddc49097cf04aa5c2ca9557cfa6ee248449689372f9e248cab682551d6e247c139937503d21b2c48e4eb78d7e1b0c48e8eb712694dde496893726ee51c448e90c52f9e248c13081e9286143169bb90c529054f269e493cd2d5e32b2a41c92304c254aaafac27d1ef951c69bb94711246098436594712a554dde9bb8ecb124657d494c891d125a520ca48965b1271520e76589232bea4a6448e94832aba24b449b956d26ee04b49bc94a9212e452487b88b52cb624e2a41cecb124624b449b956d26ee57d4096937929520de4343868b0d1a247c8df9335290624e484290f1250a4904af3892ea6ef3b2c491898b2a563b2c49195f525321b2c48e55f59d96248c49a95f513164ddaafac92d1d9624d4afa94912bde24e2bcbc923025a46faaf7c9230d6e57baafacecb124624bc49b95f5126a24b4ab69796abeb24d40f486cd12394a1e496956d250d5366a6c952d123d467e8cf95f52acd5c26b8480c6a65f3b2c4915533925e2354a99932ea3370de40665537a41e54da985d37b13ca47aaa1acd611abe0ef44965265a4ca50d449c522d926e20cc916580fabd6603c9855537aa6e247abb2c02b23b5480698592012f3a5d92877c3a32da94646059933923220dcc1d590eea16f0eac85b5737923218c4b9b5371a6e224b28c6d66d125d41fe83f918d126d4e5eae09286aa8b2484ab095449f433e849cb56039f42580a775ceeb23355dee7d0977aac2358448cd51c7a38e5932a84d19b1f425422b2fd65f23353d3e7a7919aaedb466c7d0976caeef3e84bbb5119a3363e8488c547fa8fe466a86ccfa121b15e767d0979ca08f3e8482357df9f425f7ab2ad6552335)) (q (ReplayFast.packedGroup 6 0x4c4488d52639eee498c88d53d9a7b25f7a97bcf7725ed5e6e7bb979aaeff3ddcbbf58178d66247aab6cecb2ada4de294cd09322b624d4954892d2dca4a64862891ca2bf5b94765963d22be09a49b7892f1e964594484981711ce24a48ad947b28e64a74c11515facbe24bac11d82322bd5bceb728ecb226a52a4862915b13aa4aa449784eb1212220c84994cd126a4a64b79950b2df2451c49593352e323d2c9c9550badca0954a8556f99ea65be2b36c92f2cda5704adc90912dba4e428c4d189298d3d467a88f4d2d2a5cb448f50e39d965b9413490e29fff2d4c7ff8b509f9f569c7e78e6eaf9b37c4be68df2a86b50d4bee50d5adca24bc86a9783123a4cbc49650d5adca247494c8934a4cf3ddc9338bf724d64354888974f17224c345f992eb220e5df4b4c911324c6446c9e490412fbe2d6c5b98b8d2ef22fbc991931d2ede43ac65597852f0e5734990947f2401451e359891ea2b35b9449088b503d2262c7a5892d2f4a431409690a322b252a47a9914724063ff28a3d0c50d9a4aa2901d6e509e252a409690c5116a24bc8499203044a451ca66927910923cc4be693c328323c34441966aae5b2484380972c9f9f5b9449a850708ee569a7bbcecb18c15b967658922ae172474b8581e904d2433c4965499abd65734a4c4f4f926e241ca064f539ea63d3a97bd2f72221483e827911517ee49ac97e8c0117e6483c9868b5b2dc9542ea85891f04e63df2b37c72f2cdd3ffe31e8fff12795f36765892325321b3448e5397925642941d19396a65f143cb8581e9272548fea96923f123d43de497892d21ee4cbcbe989151222248c49b8269219d43de496932f281a43dc1348ecb124543dea0690f70a1e5f3287bcecb219d4cbe99781e90d9a2472b4ac92d2d2a24ac87b8f771f9e3b2c4919299123a5dac311891900be485c494892f101a1434134812d2bea0de449c96fd24f24202bb5d0f72ed63ddc7e78ecb12464a64bf48e79227e3d2c90b892904d224bc96b952d216e3d447a6850d2d3e2484aa1893911825cb46008abd2a8a56c4345956127522474406936d04f6371c0f78c2718c22e74b4a8ce912563f147aa892d1ae60e8cae2837928e22f9cb7e9241123259b4a669517250215348498f0d1f8e1b349ae9193227238246f9817302e2571c97c57e9a16e2484ab08c27242e24a487b976b1eee3f3c765892325322474286826918c25a544958b9d19d23f14a96892d1ae60e8c49795c52fd204b4afa837925725a2c40692d717ce52a449c8dc72cda429455e94712a8a212448c868b0d0e45447868c010d9a3dac7048df319a24be697c9712a16f3f3c765892304d209cc870892ca42f3f3c87b8ecb12465a54495892d025a485a87bd0f71d96248a87bc92d1f9e5c2c28790f7123a07a49c950f78d9a24d27bbcfcf2fa624bc765892304d23ddc49a890d127224b413e8f7c9eef22ac7658923253224743658ecb12463ddc13e892f127224b41398f511e9a52a449088c12e5a5e945f3976b253224748628fcf2d2a24ac1d18c012ac243dcad88fc52fa609a42248909216e515c6e38df31c1251e46b98c2704f609e46308b9d19d23d5455e9393025a4ce497c81ef24820324a8894cd1c6e50fa7bbcecb12463f3c13497e912593f3e49b8fcf126a5034488892e9f9f3f3c49655439246141c13e91349f9f24dcb4a892b1e9a3d547e797cf1d96248c94c812d0a222474aa19135218a24e4b2b90932df25c327e7c9371d96248c096954312722424497576baed63b2c491576baed604b4496576baed624a47e786cf1eed5036a0689369f9f5dac4948fcf125a5a54495832b1eea24d41ba92171d6e4d5449b90f1117654cc8ad932d125e47ac49c576b9eea5a54495976b196a3ddc3678935242e594c45d89369eef3f3c496969512560cac7bb90f1269a585449b5653aed632d47e7892d2d2a24ac90b8eb7126e4d347bb95330d9e456cb2992d69f9f3b2c491576baed63f3cbb586cf126a4a6496b4fe784b254fabb5cd73125a3dd4af1969519d25dac9ec97df1eaa3d349328abd2a5a3fb4823982b1fce2e4c82e8b8d2d4a2fe481b8f77269a3dac49b8e0919a25d9448c862b1e6a3da48628379123a2dac49a8df128ba454cbce970b2f4a143c82d8c611fca41545fa8687184e4bf4600910921aa446c88893c924ae49f413e974c9ed33da476589229ed33ddc9a68937125e5d9448c8f350c563da47b690f11eea24b4b8597a50a1e4e5cb9b891d253224d4aa095e9100e46948f7827d24f947be315893923de44ec8d0887b28415cde7bb934d126e5c2c6308f752bc65dac9ec97df2a5a2af47f690471fce5a94c158b9320ba2fe481b892d0a1e4154613910922365e945f38bf325fa435488893c92d2a24ac49797651232462479a862b1ed633447048d730d66153440686752e6e1b3449a8df323222da49ae96f518025c2c630976b27b25f7c8238fe730562e4cb4a8ce91eaa3d349328fc508ba116c99c953729665e7487f90f4a3231b3494c8934aecb3ddc9a68937125a5a544958fc52eca24748629175232251327bbc92d1eea5a544958fc51eee2464bb291db123a25248628ecb22ea248c99c82cb073a5b248ad9287126e51c4a26c6cd12694a1e49690c51eea3ddc48c969512563f1494388bb2a6624bca388675106a513449a50559246) (q (ReplayFast.packedGroup 6 0x4354909891d0d66247c36586cd125e24b48838939224a3f9ca3d8ea12caa24acb7a890922b24e4a750d1071d42026c8cd9134a1ab24b4a6390d513aa456c945965b2e5a605c48e565b925a531cb2d910726f1596e496965b256239bc5ff93c3184e498ca9d93d9123e5534a5490d522b624b4a6389d5212239e48818d7328f2246448e8b6b241e5d9c7a792352b320524bbd932f126e4e644948cb51102220c794950b29b25734b5f953527962d6c5c896a516e61ad49908abd239e49ac8cc956d1fda502c764979b19ce5e746679256a56343544ea915b125a441c8cc92b129c2247273cd0d513aa456c4968e79123a431499686b3123d5386862932d0d66247a73cd0d5125a531cbb389371cf24314a7081892cb539e673c91bf21aa5d9c49b8883110224b4a639599196a24a4a3c92351e9e27548ad91031ae62464a9d93d916d6413c919891f17fe5cb49bc909729523bac61394d924c60524b6e93352a165afca9a8b5b17225a945b9932120ba2e34935980f2f364bac9e4977f24ce2e747bc94991952330cbc2976f263a4c8c81e905b2f3a3fb435a8abca4cf309c93193c924ce5de481f972b207a3eb49918fcb263a5dbc87597852bd657347d78f431e4d48ce86a892d298e456c4ea928aa37f24b4a6390d513aa456c343891f237e48cc0bd901aa1ab435482086b3123d41064968e6f2e33531c8839134a8f324b4a3c891d0d9a5c64359891f1cde596c8208f7ca3a3561487888db23a151e69079767125e24dca3c97192622566449496112fba471c94c97872ad95f76bb3892f28f25c6498889372b3224a4b08920f1cf24a64bee956ca62324b4988891f1cde441c94c53118d6643528e3d767125e51e449b8f35238e24ac90797dd2ad960aec159310a5fb60ac97e5113a2264bea933d82b24cd498e8899262ac0760acb0157a5af4a55727bbd82b1eed5426c159508a4af5e9492b52dfb0564b7aa57d82b295d40f6c158beeb01f60ac5f95321b0562fdab1ad82b2c6a32fc990980f19494a669099767125e51e4b8c9134a46b00ac48c51cfa33200ac8e7577bad2a247cbb389372426483c820977d12421a1cbbd8eeb26f13d3e9099767125e51e4b8c9767125e51e49098e07126e3d3c91a93d52532542c6e3903d2ff22204bcb891f0d664352bcbd213125a483c8209796a53324b4bb38e071e9e48d49ea892f28f2484c49b9299304639bcb0397731f9a5f3c4f08dc7207a36f46dd885f10b6115422984511d9643149529767126e484cb038e6f241e5e1c900947f07c60f841ec906d20fe4decb1e892b1cfe565c01b8e9527363e4402b95db233d4a66bb3892f253251e6a3c8936a53324b494c981721a94a668ad965c9e9f5cb449797671e9e4494acc8929125a4a649d7892b2adb24b49099767126e4664883956d2cad4ebebb390c7126e2424909965f10661de447793aea5335d9c8ad8f4f2cb9484e90792132efa2482909c92d2ece24e4497920f224a3d3cbbe92132532410488391992b5154ce7a78937211654caad4d767127224dc45a965f1256449444195a92df25332bb3cf4d241d4ccebd293332ecd531ebe994c7281956668ad89d52b31483eb96892d241e531c9ba520fa41e5f4ca06d40d2425483eb969374a227444cc15d7a517cd3e867d0982b123d4c468899263262230a497ed53b27b24bf49078bf7173a578c7fb50a5ad164292bd2d7a5125938f61738e3ca31324643109188a2bf457c9209419214224aaa21c92f2a2a510a845d63d125a24ac90991072332422cadc8929125e203441a867523194cd648e93351dee4dcabc1d0cf125e5e0c8ad912512724114a6b9134a08b441c49654d79cde535abc1c92d2f064114365891caf07433c49789d52f0551e6488940cadbb2474b969398a1df441c87750cf8d9e433a848d0912db9433e7a686cb123a5cb486750c9a19251e2867d507219e24b280dce6f3046406a888cf4b2222475a94ed5072fbe4a7494f570bae1624749c893970d66247a85ad0b52dc93b2e765976ca12f5b947659096af2f3b2cbcb51359d9644d2bbdc12d2dc951f6a3e96e49fcf5b947658fe6a24b4494b7257a5af4a5b927becf7d2dc9438687096e4a117422cb724eeb9dd65b927bbcf772ef54e4e7659392aa133ddca84576f9eee5dbabe6d7cd2e995c36b8696e4a4af3ddc92b56f5adea5b92a3cd7cd28f154fe765953eacbb5974b72565bacb65b92a39cecb28e5443688696e4a95352a4b72532da65a5b9296fcf7725bd4f56be693d4a95f3ddca5753219eee4c828dfcecb237d433e76590cea78709d4b724ffd83de5b92901c1e72dc9480609896e4a8ff047cb725787854e5b92820c98b2dc95df612a96e4a20f04b4b72530d84e65b92ba7c27b2dc9444615096e4a65f0a6cb7257dd85325b92737c27d2dc94de67659378a6df3b2c9b7572d83d25b927a6c2692dc9531e28796e4a7235b94287892ca72f5b947658fe7125a04b4b72570badca07a4b85950704be4dd44965423adca508c9cb53759d96433ab85d6e5125a143cb8581e926ea1b0448f56dda55211d449a509186c624d2b8cd6e50a0e24d299ac4191269542e20f8934b04711dc49a529d883a24d2909d2132dc951ee22e8934afbf116c49a5507aa0e5b9288dc37d1269475e8eb892e9e53220c79452fb9eee4bec88d53119eee) (ReplayFast.packedGroup 6 0x21aa531cbbe920ea98f435449694c7123a441cbbe953f0d66247a86ac92121aa42d4883892ca1ab4354909891d218a24b285ad0d52426247485a86b3123e1b3449c9783116a24dc867917522b64fec954930d125250e483f892d1e9a438c89a91292b3e443410c8223073e48640dd81b323363ea473293b6a2eb24bc86a89392f0622d449b9213123a42d48ba89191e6a22fc83f930d12525e9434586df2a2a3d34871913521de24aca7e90f123a2444285ad4c7125945d6497930d1252435449c9783116a24dc867802d22ea031c85a90ef125542d649690d52426247449c9783116a24dc83f90b52cc61acc48f5783a61a24a486a9213123a24e4497892d298e4314bc191072642242449b90ef1256424c48f953b123200b48e09175018e3b4485a9662aa774354909891d2a764f645b4904f261a24a449694c72f062af48c28939125e4c844848937121a52a4a3d923f1fda411c7d08b9320ba603c8498c0130564bf497592f72792441c48f8fe7184e60548ad8e0921de24ac9c997cd1e96339c94e90c51ae632dc79a862324f65e94a9b95350d165e74a849257173a405441c95152cd9424e86a92130d662472a54d0d524262474a5486b3123d52a649694c7261a24a4bc1910721aa24bc909891d12724c844848937226a52a44f190c5121a4aa484993a12cba46147f382251ea60324a0c8e3ca64324b49868929298e441c86a892f24262474862918512724c8449b97cf2cbe595c49591472126428cb6a839d226a588cb865321a1aa484c48e86cd21aa24bc496930d1252531c909891d21de24ac8839321105e5a947f386b3123d4c8649790d5242624749868929125a531cbc190ef12564e4c7a59107218a4c84400929b2b8257c4858802d12323cd49165321925a531c88390d524262474b528fe70d66247ab52d53b27b243549098b69209e4c34494892d298e5e0c94e892f123a43bc49595352d4a4c845c8953716b62dcc82e980f25fa444c55e8f4d2d165c2c5ce977725ee4f248839135295235cc8c28c271ea23d4cbbf94d924ca3eac6578fed2c064c74bb790eb22be5bdc48f8c011f9e3ddc8ad97cd251a38228afd18524ca24b498694c7220e4354909891d218a35cc65b893922be3d847048c9d2f095c2e49694c721aa4c344949213123a43bc49593931e96441c89a94a90c3e5c2cb44932928655a2e909891d218a531c49c87fd10925a2abc2d7852f99461649790d5261a24a48c288832d2a24e4484928d224a43bc495568ba20e5a2ca1150efa1de24b28c2d695261a24a48c2915b13aa446cad389372d2a4c3449497d31f8224b488390ef125659bc7308f4d2219461649b90d52d2a4c3449497d31f824614909891d2f4a1a1c48f892d218a441c877892b2cde57c406495c126723b444979663acc6441c909891d218a24e47a697192d160894b6b916d231959be9868929230a4354909891d216200b448c86232cdd5a56a63892cafa7433cbc189372fa6220cbe7530da61a441c4964f51a1aa24e44608f50a61b4354909891d0d964c348ad969521ee5bd486a9213123a24e4497936f1e9a24dc45a908b23d54dbe9b794c712594dbe9b7892d21aa484c48e892f101a43dc49c90c52d4660d4b7e89091fdd4c3686a9213123a5a5430f90f7261a5bd449c93332a663d34871912f2a0e24b487081c3125e4314a54880d2dfa463441c8835104e20c44959675227a0e8cacd907f1e6245d4b069433123246247ca872929e15a5686a9213123a1b3486a8939173a5a5445a96f9242624745b4953b27b2413c55e96f52a5a3fb48238fa117264174c0792fd261a309cbcd91152642444c9e48ea1125a35cca6390c52e3252a4b8e917501524ce41138221044a52848558c0116a245acae082e925d64464bce90c7196a5dfcbbc903d26464c74bb796992aa624ac67490a3294e0ef449794932386449493c88451e9a5a2ca398f65288651f4345935d278e5e92aa9c9392aa640e48718f4b22ca463281cd0391272381c89297f327a95a66b4c90eb19c24b8486a921316d22474a1a962d2b9e58d2b8ec92d21aa484c48e8b9d2d2a5be448c8f352f4a1a2c909891d218a531c49c892f101a242489296fd2e3a3d3489d90a4ad2b4354909891d2df24ccc5b4953b27b2413c55e96f52a5a3fb48238fa117264174c0792fd261a309cbcd91152642444c9e496951d4224e449b8e091e9a438ca8397cd1e96480c7fe892f1b8e44d4406974f125a4314b5196fd2fbe463486c95852ef240f497f977f2d324b846b996752b36466cb848f3122ea5834bd289192caa1a1c311892b19d230049ae90a321de4c8c65a931d2ede43ac67093192a061ca49029277235a3cdcbf38d6129421f4c3ea8e651ffe3d1c81a8b8525be52bc6608cdd21915f9e87597e72f0a38e464d56f9adea4354909891d22b62754b7c892d2d4724dca8391351e9a4314b5192a9125608948ba9654adf34354909891d127222d4b7c96f312595be6a63892ca61b5bd49869719125954ce86a9213123a24e449b88b52a655bd686a9213123a1acc48f4ea19d42531c4964ea1a1aa484c48e892f125a43147e08939220e1b3435986cb123e3a848ad92a9212644d4a54930d044a45d4b2a892b2dea22d4b7c94cc9d43)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000122000000000000000010000000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000122000000000000000010000000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000122000000000000000010000000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 112, 181, 185, 188, 224] 0x100000000122000000000000000010000000000000100200002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)

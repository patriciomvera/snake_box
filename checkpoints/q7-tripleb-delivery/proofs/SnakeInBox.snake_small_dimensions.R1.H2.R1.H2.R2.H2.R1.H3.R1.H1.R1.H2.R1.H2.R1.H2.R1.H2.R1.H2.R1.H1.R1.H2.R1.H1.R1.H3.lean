import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718c3)) (.fork (leaf 0x10a177) (leaf 0x13b846))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xc05792f0)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5a034)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf5de4258)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x10d613424)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcf597242)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x102dfe260)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c728e3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x13583a)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1328b4)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xee5d5254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11b806)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x11fe38270)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x12e8ac)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb824c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110619268)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a473869)) (.fork (leaf 0x19626c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x105603262)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x110197) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xea5cd252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb355f2bc)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c638a7)) (.fork (leaf 0x12622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcb58f240)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xffdf825e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668c5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x114e22442)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2444788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12581a)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10ae0e264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf1ddc256)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbc5712e0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13a844)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e88c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf85e925a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12689c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615428)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x103e00260)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129822)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb155b2b4)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x120890)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xfedf625e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x113e2043e)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd85a9248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x109e0c264)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023f47c881)) (.fork (leaf 0x1762744d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x10c175) (leaf 0x121e3c272)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da39462865)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf025c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x108a0f) (leaf 0x11161b268)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844e891) (leaf 0x151872))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a8a4)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb5563234)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11de34270)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcd593242)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1308b0)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f195) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe65c5250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1368bc)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10d18f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d80a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x125643484)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x128649276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc157b2f4)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10de14426)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x122894)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1035ff260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe7dc8250)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc8589310)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12f8ae)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x11361f26a)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x124898)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10960b264)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xeedd63aa)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1398c2)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfb5ef25c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b45582b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2444688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x105e04406)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeb5cf252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xb4561234)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x138840)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee39c71867)) (.fork (leaf 0x18622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x121812)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1005f93f0)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1288a0)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c6b8c7)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x115623444)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdb5af24a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d452825) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x133836)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x124e42274)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1348b8)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c72869)) (.fork (leaf 0x15623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x131832)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023e4748b9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe95cb252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb255d2b8)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xca58d240)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xff5f725e)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x114621440)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x114a27)) (.fork (leaf 0x10e18d) (leaf 0x141852))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd95ab248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023e460881)) (.fork (leaf 0x1762744d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x122e3e272)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfc5f13e0)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12781e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x111e1c268)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227448821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10760740c)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6565234)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xce595242)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1025fd260)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2644b893) (leaf 0x14585a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe6dc6250)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x11762726c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11318f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x126645274)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x101147) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e638c59873)) (.fork (leaf 0x16224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10de14266)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x122814)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x102dfe3fa)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11862926c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10c17b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f82e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1358ba)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x124818)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x107169) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee5d53a8)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb7d68236)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x139842)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3a472865)) (.fork (leaf 0xf61cc3585b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfadee25c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb836e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x110619430)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123816)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xeadce252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x11a804)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcbd9031e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xffdf83ee)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x11562326a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12589a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10ae0e41a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0x1762744d81b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf25dd256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13a8c4)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 7 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da39471865)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc2d7e23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6a054)) (.fork (leaf 0x13a2544681d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134838)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728a9)) (.fork (leaf 0x19623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd1d9c244)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xda19416825)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x103e003fe)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1298a2)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb1d5c2b6)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c841) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc9d8c240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xfedf63ea)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11462126a)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3345686d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e478881)) (.fork (leaf 0x1b62744d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xb9d6c236)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12263d272)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da39452865)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfbdf03de)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba372)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x11161b434)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x107607262)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xecdd2254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5d64234)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11e635270)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xcdd94242)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x101dfc260)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe65c5388)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x116e2626c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x125e44274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e80c)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf7de825a)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12681c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1035ff3fc)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe7dc838e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13783e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120810)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x113e2026a)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12b826)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x108175) (leaf 0x12163b272)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfb5ef3dc)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a625449883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe05b9370)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x110e1a432)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d239464869)) (.fork (leaf 0x15a2744688b) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422744c821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12a824)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4d62234)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1388c0)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce38c63867)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x121892)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x130830)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10e195) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c668cb)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x13683c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63d479873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x125643274)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x73066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12e82c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b736c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10fe18268)) (leaf 0x1ba36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd259d338)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4c821) (leaf 0x150870))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1318b2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d197) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe9dcc252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x20220430841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xcad8e240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xff5f73ec)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x114e2226a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x10f18d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10a60d418)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c470881)) (.fork (leaf 0x1b62744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf15db256)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12363f272)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c868))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfcdf225c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x111e1c436)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd5da4346)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x132834)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeddd4254)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb6d66234)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xced96242)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1025fd3f8)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10d613266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5702e)) (.fork (leaf 0x17627c4d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbfd782ee)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x126e46274)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c9c5154f31943a3cc478d8a0e9ed73cc45054f6991e61aea7b3c8f709993d9647984b49ec723dc23b4f6191ee11d27afc8f708e53d76479846a9eb723d41004f5991e207c27abc8f102093d5647a80709ea707b435c890c9ea308741b74f4f921a1abc42488249e9b033c47d4f4b98021b1c6014f4997c63bec5f24f4795ae15cc56c4f458c36187430f86211de61c14384891e9e8700e44844f4180be016279fc907048a371c1264f3d91fa16944c285a29e77290c5228f398962240278bcac91df22b2a788cae715d23c4e47f8115022e240c2be890e9e432b5c4a68ad89e3b2c0c78cc13f11fd3c5657a8f0115ed3c8e279809912093cd655a8ab3150e251c5444f2f953a02fc54f4f379e6e2abc54e8a9f1e523cdc7968f1f155e3cbc52e8a6d14fe3cdc78f8f2b155e3cbc5588a95152e2a1c5448a7b14d63cd452d4f2994e225145394f2f953e2a74529893f14a93cde79b8f2f1e3e29bc7968a611e5229447928a411e463c5478c8f1d1e423c4c7888da51b462742788cf1113bd3c4e78989ec9e433c844fb4f1d9e3a281278ccf1914293c5678a8a249e473c8c5194f2f9e3e3cb47958f251e4e2a0c5428a7114e629b452e8a5f14a629545268a3b145a3cbc78d8f17141a283c50489fd1cce27ea797ca1d142e28640638f2e9e6f3c7c7968f2b15322a6c5438a891e6629fc5368a5f1e6b292c521893b14893cce5448a8714e2250c5394f319e6227e477a89fa9e633c5c4fe4f2f8a4623ea78fca631dfe2992796cf2b1e52293a795cf2b1e5a3c7c78d8f17143e288450c8a0d141e28244fe8e6513f53cb67938a2e9e573c9451e4f299e523c9c7918a309e533c9451f4f27944e3bf45144f25946a3bdc51b4f239e2a3c7c5114f159e323c545094f199e3a3c645014f1d9e423c744fa4f219e423c8c6d18da1139d3c8e78889dc9e433c4c4f54f1f9e2a3c6c5084f159e323c545004f199e3a3c644f94f1d9e3a3c7c6d08d9f13993c7e78889da9e3b3c4c4f44f1b9e2a3c5c4ff4f159e323c544f84f199e323c6c6cf8d9d13953c6e78889d89e333c4c4f34f179e2a27bc78b8f191b3636644e34f199e22275278bcf1313c53c5678a8f171b3a366c4e44f179e22275a78ac9e51e2723d44f04f1191e2274a787c0091306002a786c0091302002a785c00912fe002a784c00912fa002a783c00912ea002a782c00912ca002a781c005125e001a780c005125a001a77fc0051256001a77ec0051252001a77dc001124e000a77cc001124a000a77bc0011246000a77ac0011242000a779c8f711e6246a778c8f511e22462777c8f311ee245a776c8f111ea2452775c00b11de0022774c00b11da0022773c00b11d60022772c00b11d20022771c8e500153b86471800a9dbf23840054edd919a002a76dc8cb00153b66439800a9daf21c40054ed590de002a769c7f500153b4636d80069d9f1b640034ecd8dae001a765c6d5000d3b2636980069d8f1b440034ec58d9e001a761c6cd000d3b0636580069d7f1b240034ebd8d42000a75dc69f00053ae634d800a9d6f1a640054eb58d2e002a759c69500153ac6349800a9d5f1a440054ead8b1a001a755c58b000d3aa62c480069d4f161c0034ea58b0a001a751c583000d3a862c080069d3f15fc0034e9d89c2001a74dc4df000d3a6626e80069d2f136c0034e9589b2001a749c4d7000d3a4626a80069d1f134c0034e8d8936000a745c49900053a2624b80029d0f12540014e858926000a741c491000d3a0624780069cff12340034e7d8916001a73dc489000d39e624380069cef12140034e758906001a739c481000d39c623f80069cdf11440014e6d889e000a735c44d000539a622580029ccf11240014e65888e000a731c007088a0012730c0070886001272fc0070882001272ec007087e001272dc007087a001272cc0070876001272bc0030872000272ac003086e0002729c003086a0002728c00308660002727c00308620002726c009085e002a725c009085a002a724c0090856002a723c4270011391621280089c87102c0044e418812002271fc407001138f620280089c77100c0044e398742002271bc39f001138d61ce80089c670e6c0044e3185ce0022717c2e5001138b617180089c570b840044e29842e0012713c2150009389610980049c4708440024e21841e001270fc20d0009387610580049c3708240024e19840e001270bc205000938560eb80009c2707540004e1183a60002707c1d1000138360e780009c1707340004e0983960002703c1c7001138160e280089c0704a40024e01824e00126ffc125000937f609180049bf704840024df9823e00126fbc11d000937d608d80049be704640024df181fe00026f7c0fd000137b604380049bd702140024de9810600126f3c0810009379603f80049bc701f40024de180f600126efc0790009377603b80049bb701d40024dd980ae00026ebc0550001375602980009ba701440004dd1809e00026e7c04d0001373602480049b97011c0024dc9808a00126e3c0430009371602080049b8700fc0024dc1807a00126dfc023000136f60028021000d36ee002801f000d36e6002801d000d36de002801b000d36d60028019000d36ce0028017000d36c60008015000536be0008013000536b60008011000536ae000800f000536a6000800d0005) (ReplayFast.packedGroup 6 0x292c52f8f2f14e629c455a8ab314a6295405e851911f53cbe5368a5b14d62a0454a8f2f15553dd67ba8a7b1ef23cd45484f779ef23cd47bb8a95155a3cdc5634f21a1ca2c32879cb21163e43cc5878f21162143ce7c08ae11f123e44793d0e516153e067c08f271e4a2ab48798f77152d3c9e5618f25154e2a7454f8ac1156a25245594f25a1e62a4c5488f3321eb3dcc53b50f39ee63dd453e4f739ee643cc87a8f251e4e43c479850f59e762922879d0dd14b143c648488ff143200ec50b50ef97aa3c145eb50ed981e3c0c60850eb983a426c60f50e799b21fbc66b50e9a1d2439c4868d3d10ca34ea874c90721d2439c4868d3b10ce34f2874c8fd1a760e0c69e50e79a76421469e5017a02e359c8588d64a02f243480b8d67216e359280bd01712253dbe6c38f0d1b113c766c78f0f1b213dde7ba8a811eee43747968a5c9eeb3dd478e8f3b1edd3c7686e8a5a9e77290c4808a451e763fac47c50e5a1ca3c7448285951605439647e8b03027224427a5c909180630047a581ff121d438e0c18902a1c3240444c90df8ae217a286eca531fe6295286dcab3156a15742ab8ef2a1b3115c28650d79de63bfc77850d5920e1f4c48384630dbe1bda869c90d1d8a3afc40f50d1920e1be437f84611d7e3bca867c7db0fb2247a866d0b710ea0f4a865c5ef120143262b885eea18f347c1aa8d20a18b3c4c7f9860b0305430e48688251366209a860c74d121542fe2f38900a17b2e2c5c68631120142ee4898885137a223285cc18d12053d46488838b1ea142de1ef90b1121942d61e78912a167168447e4f199e32165448250b1915e2402857c8fb0a6e3a3c856c5431de542ae483824d1e7e2434192831d1c4e37f477850a9912e2432853c37306fa2472852c51311f1428e19f83411de1428618283031dd9427e484826104ca24dc3f988faa13b1c0c3868ef2a13724441178908a133242c3a989b30ea93a3e47d85371d1e14ca84bcf9d048d42563a7890aa1270f7417783d4a1232084486508f8ab2156c48f508d9096211c42288491de6154c845c555123d422668f884d1a413b4e3de89990f7d3ae675c8ed3123d421e1f181ef103a0c7a842c37b1221420e19c8951066542065c58199171941fe63f8735190141f6252850ca0f716d42d8891ea0f316cc2dc891e9ff31cbc7fc5077920a16442e98656a0eb173c2e690738dbe3bba838c72d0dbe1eda80bcd651ace405c44e890aa0df241434185d10cb541b63368656a0d71e1c3c08ef2a0d3097c4845067967a2d4a832c76b13221d92831c0d311f541863ab890a9d13130c7448fdca0530bac814505f8ed6264c3b4505d86b62472752cea511f9416e47d81b701a941662c890578ace157a82acd4f1e123542829c2ef07a5414668f8d2110a62154779504f91f641360dd80d4a097035447d50499de61ab43ab50478fda3f72822c8fb127a033a821c889135a223a7f9cff3099223ea820cc7b192140fe6718f0719c940be6b8902ea07b23ec0db80cea0770bdc1e4503992e60f4281bc617120540d617783caa067241427888d70cb540c6484839104bd404e8098d7aa05f404c6bc501ba036242a816c847108a247a815c4e70a1d40a61ee83d2a04f2104487502591f219b4272850ea04707bc35b890c9d4723f42d08ea30b3d3a967548ea50b3940862b68ef2a03f24241c88260a03b13c446b87baa0370a7c4b582a0a0033a6480050199a3e0d0c69050179aca0f8c6b350158f06247a809cd751e1635da808c5d50ba63bba803c729200d403e32c89ad0cbd403647c866d09ca1432805c4eb0a19402620a8fed1209401e3938eee9eb73d6c802c6c7121d400e190896b064540067648ef29fff3b447794ffd971606445c64fed91f219b47f64ffb8d66225c4104fab9f56242a7fcc72d1ddd3fde4848ff512da097a7fac26312113fce03784cb12053fc61e689129fdf3c2c156840c9fdb23e43e984f10a193d5648184cb1ea93fae03284b312153fa6486831d064a37f419f8ef09f83088c7e04fbf80be3efc44d890a9d871d8476187669fcf044c1984fe59136221a7f1c903021606327f0c5ab0b623f127efc6c30ec13f763b489b50ecd3f6e0bb89029fb3234444a886911bd3f5e44d889f05353f5640288071ddd3f4e28888f89fa30bdc7e7c3f507913f363f387eb123d3f2e1fc88c912053f163b88fc49f931f2c3e1891e9f8f0a141438eec9f573eac3a98fc58eea3bca7e1c51511f13f0610f8eec9f7f01842f44fbd92060fd47ddc06d03053ee61fa83f70c253ede17b890f05de0c1c48688ad1f613ed64818913079237540c14fb381b2036c7784fb18d6221244114faf8e221c547774fad80da22ec4814fab92161d3c76487529f530f842f44fa784fe09ec7764fa591f20b2402f80b29f470a0c1408eec9f430b6416e8f9f8e1e1eea7cec26904de3bc27cdcd971b4d3d267a48bee9f333d245f64f979e922faa7cacf4917d13e4e7a48be69e2b3c545804f919e2a2bfa7c7cf1515f93e3678a8afa9f173c5457c4f119e222bca7c4cf1115e13e1e7888aee9f0b3c445764f839e222baa78bcf1715a93e0678b8ad29eff3c5c5684f7d9e2e2b3a7bdcf1715993de679b8ac49eef3c7c5364f759e3e29aa7b9cf1f14d13dc678f8a669edf3cac5254f259e4a28ea7b6cf2514713c9e7938a2c9e37)) (q (ReplayFast.packedGroup 6 0x3e627cbcbc11f2d43be5de8f949f27490c7c990ef177644745e550efa1de2f62921cba524832e3c91fcb79247b2d8c91dcb5124732cec7bdcb271f0743945894f8b95724372872d0e921ca3e2c7c18adb156e3dea872d0e5160943a65508f6f94ea2a2a7b8ca091ee13c765038f709f373e6c78e8f6f1b193c7678e8d949f373e6c8748f6f1b1543a678e8d92a0ab41546a690e91a85415682a8d56a1e343c46a590e91a8143c682a8d549ed73dac6a490e91a7d3dae82a8d529e373c6c8738ce09e3740fc6764f6d9eda439c66f4f6da07e33aa79dcf3b21ce336a79dd03f19cd3df67be8f3b1e96303279dd0ed18353df68758c289f0b3e147be8f4b18153df68768c189f0b43ac6134f879f0e3e147a58c089f0b43b460b4f87a1d630927c7cf8f1f0e3d2c6034f87a1da30527c7d0eb18453d267a48f8f223a2f4a7c7d0ef17c13e667cc8f8f223a2f427c7d0ef17bd3e5e7cb8f8f223a2f3a7c7d0ef17b93e567ca8f8f223a2f327c7d0ef17b53e367c68f8f1efe2b7c7c34f8da1ca2c2286ed0dd1f1a3e147be8adca1bb43945834f719ee2437479d8f6d1e363dac87852378aea240291ac465225e23e2919c2fd121e0bd43ff890ca46335148868d46a45f3334665922f19960b2c666522f8f9e242a916c7f311f60b74484522b8592242c168870f0ea5423677b808900da0162829c91307ba414a82bcef920ad423e4228847211e423283ec8f909d241f2914c8b7121e22ec45e8fe71205489e87c868c9fb722dc48988c511863f6c1e452259226226440088869fa33f44489522391f2143c4c68fc2a4431edc4cb87bea43f24042f8898f0bdd41168229062a007400c486500fa01e241290ec3d11225486e1e48912a4330f4c48952178662243a90ac6151205484e3088902a42317b4480520f8bd62402906c6131205482e30789029e0b3c1434e52098b4e23f2903c29b1215481677d86a2a407208c4865201907a243a8ffc83f121d47f678588cea3f73c0c36e51f99076243a8fbc843121d47d605b88f8a3e7143447c51f18a1e23e28f7c65b120947b632b8904a3d73bfc27151e98eaa242a8f3c75112153d9e7f98f66a3cb3bec0ec51e38ea6242a8f0cf070fed477e37f8906a3bb1bf448351db863a24328ecc2991215475e14e890aa3ab0a7c48551d38546242a8e8c2a11215473e780858ea39b3bdc02c51cb816223e28e4c0bb11f1471e05a88f8a38b02e447c51c3848a241a8e0c243120d46fe192890ca37b0c6c48651bb864224328dcc31f121946de191890ca36b0ce448751b3866e243a8d8c335121d46be780812aa35b3c241d151ab82a623fa8d4cefd0095469e77c855ea34b061c48151a38312240a8d0c1851205467e78281c8a33b062c481519b84ba24228ccc24d120d465e1258906a32b091c483519386de24428c8c8251219463e413890ca31b168c47e518b8b3a23f28c4c5a511f9461e37a8906a30b167c47e5183905224328c0c6f7120d45fe78688dea2fb1bec483517b84ca24228bcc25b121145de4448912a2eb223448951739e1e239a8b8c885122545be32e8904a2db17a4480516b903e24328b4c88f1225459e4458912a2cb221c4895163819a23ea8b0c0cb11f5457e1e58912a2bb068c482515b8a7223ea8accef70939455e29e88faa2ab14cc47d51538a7623ea8a8c53511f5453e32f8904a29b14dc47d51498cb224128a5c655120943d678784289e530d141a4891ca25f00b4015890708d223f27bfcf7f225e2af455f8ab515663cd4794912f157a3cd45598ab5157e152447d8a9f15462a3487a8a711e4629ca794c8f901c223ec54e8aa3151a43d4792ca710a0229ca897d12f1e4a2a7c54e8f291e4a2a748a5912f229243d45478a751ee2437479d8f6d1e3643c47b58a07126628228a5cf25153a44bc47c8a89151a452487a4f29950e2a3479490f4a29329c40478a72a28f32a48358caaa28b24143369076a287089c1168eeca283025c04a8eeca27f23e433484af1fa544f609d88fea27723fc085816102a544e647c8463204944de3da89b70f753fee7fd890ca26b0bcc776513381a223ea878d0f114353c967928aa6a02f405c6b55131a02e35a2897cf2515513cee79d8a46a1bb437452b512d8df2241a895cc5704e23162894cb8b0c462e32893cca90eee32aa892c06d0fda23ea891c7d320e21edc3708eeea243426c11487b6a23f3c0c778511d979243e45e3511b97322e6c5c58b8d16fe258c5bb51198c1a240a88bc249120d44563e787c9120e08741225113917a22dc48781fb0671444627e8654a21f199c32b510d87262422885c113066d4426483824d12620922883c1e90535441608888fea2073f243dd51018ee61dbc48f4fcf9f9e244a87fc90d03d20f7418e50fd88b61bda87dc8db08d943e687c90fb038223fa87dc68911f543e648281b50372240c34588faa1ef05ec0bc8eec9e63131c2994f79920e39e474086f49e5f0aa43bb890a9e6709844844f1f921a0bbc1bb831c9e5b0ccc4874f2b9dea114a79bc90d067a400a7bac9010be2267c2f64f778ad217a278bc9030af218743084f118e361c5c7774f1598ae09e462c4f218f7226ec3da50f3a1e63c8478a8f111f022b9478b8f771eea3cdc7958f2d1e3e2b145598ac714e23ccc7978a7314e22ad45598a43148a026c28488f89e5f) (ReplayFast.packedGroup 6 0x16bc59c53839a3e21646905381966e057459c537f9f8a41947ee86c1097e3bca796c90f1e5a25b48d9537d91fa15ac2d79188a6f71dd425f8766a6f3340468953779f223dfa9bacb6116d14dce06d88fa9d33418474c9094a6e33d4c73e536fa6761d829b6c22b044a3bb29b5c16d02de3bb29b4c90726d223f41bc890d0d66219473e5369920e1184435932ea6cf00c48d55365921e343c80c927f1a2e349c99a536397e2408c5f95361916e0ff448752b199964ac4666535f97e23d4c5f9535d8ed63a4c3b0535b971618ac5c653598ac2469a9a5c61b26954d5e35691df1d9a41828eec98923b94d562b888fca6a72ad455980f101ee3bc29a8d1a71ddd3a9e75390caa69b4d3447d534f9e3223f29a6c1b722c14d2e310891ea69332349a3cca119694d1602d91cca68732d4661534197e24c145f9533f827a241299ec38b23254cee0fe91e49cf7461473d9188a673341499bcd171a4d3cbe7978ef0a66b4a1c8739013249e3e448178f7ea667187c779533196d22dfa963d2c712214cbe89689af22f94cb62539158a6573b443b44e81895a1d62987c8f9120e117c896930f1d02262c8525329894645628aec90512ae4572993c461225a3a0c85952159d5a3a8490a53258d6639f68c08e7d23bd41264858fab1f8a12b482453239f8a3bcc35691e8a64323ec2a084bf22b54c7e09e8910a63b241c231886323014c6e2619158a63323e43ee8463262f23e4257867723e54c5609e8910a627242c7798fc5095a47a2988cef31d9e3b1c8b550b1916242c4485530f9d0239f48f84e97a2da3a5c865530d91f215042548fd29ecb243496a8f64a61724341bf88fd0ae2219c8c753098122024c77653078cce4bc433053059ea607ac48553038f8e1f5c8165301920e0dfc01491c2a5ff46944a791a2a5930f7496452fd81f603e448e52fb915a240297cd14b134647ba97bc4591e554bd647c908f25aa117491152f3921a247c816885b23214bc62c985911ddd4bbe22d8f2aa5db46544b49196a5d7242c25388ad25d5415e2c89056a5d7242c35992aaa5d323e425585411fa54b9e27e88f90f9a12ac2a0866d1fa53d964869183231e1abc2b78ef29d97463c7659090a59f242c9678f64a5cb1fec3fe8eeea5c71aa490252e1827a04c447e86671e32453a96fc377258d4b7681b89a124194b6e85883dd22cd4b666e28dc923894b5e70091b6a5ab21244258ef2a5a704f409888fd1e3241b2968d23305d20bdc486889922c94b3e03292cd9e7223e2965d0f9036247ba964d0b122c94b1e4ad9192a26b0bc489a52c59bbe3bc2961c1ad037a2472960c1dd23c940a68148912a57f47b433081710d06240a95ec17702ea3bb295dc1e123c94ae618082ff1dd94ade0aa81591de1420e841890ea16342c41f1890ca56b240c085819523494ace27a9158a5630b3c3ef890aa55f20044018eeea55b4ab43e782cb12154ab63ea89069ea73d4c35a8906a557242c3e49094a5530ddc48882e91ea1471e3818271120d3f663e88f0d0cf23f628e4c8f9239224e48e352a799fe3452952ccff1a213cee6798ccf1e754a8e6568cbea543321464f529f990a326294ecc5d18e54a6e8758c46a53330c462350ed98623132877d0ef21d948ee5c88ba6a4872e445d64f93a4722dea7c7cb6516f53e565b28b809ef73dec5a950e5a1ca2cba88ecb15165d491e8728b28a4972c545945249a492492c6575249a48a492464d5245a48a491c64352459e96491463a4f4b9e96447462f4f4ba1d63d2c62450eba1d63e547c78f9317f143ae8758c329f2b49047ca9243177d490691f9241175148fe91e923f172548f691c923d16f948e691c923b16cd48e67bd923916a93dee7c18f7b167d3e0e8728f8316553d0677b8dad1f463d02872cf8b21ca2c5a887c13d120a04c40a1910f11f9416677c88030ba6416294bc6791e1a1f6c43488ab11bd4a56436847ca527237431a529191ba1342947c8dd08f54a3646d84b6a517070c0d552898386042280bc2df00e53dbe1cc8362a1d30e640834f73884207ca7c0cf811ee543767c08aa321ba43a455d4f8b9f023e2c7b78aa4a0ab415480b524da49a405a928d05524a14a1e9269250a50b347469652839a3634b2940cd1d1a5549fe68d8d2aa4fb33e4685527b99f2342293cccc71e3549de6538cbaa4eb329465d5273994e32e2938cca5197149be63d8c92a4db31f4648526b98a631a2934cc5518d1499e62a8c6aa4cb3df461e4f4997663d22931cbb51e9149865c48b9ca4bf2e1c5ce525d97122e7a92dcb5b16e149665ae8b72a1e743cc5a55257a1e62d227b9caa31f153e067c08f7314f13e0653a8a8e9f3735fc7cd4f7f9afa3e6a7c4cd7f1b053e466be8d82a4ab49545994f27a4aa2cc2879d25521e62cd27c6cf8d1631495692a8f271f223e247bf8f8115c549567c68b1ca4a73e3458d4f9b9b023e6a809cd732025405e6b19016a4a3358480b51319abe44c2927cd5d2261415669c9054a49b34dc82a50f19a6a43c2873cd3321e13dae6988f6a9e37335478d4f6d99a63db281fccd1207e439c66e503fa07e33a2925cc972493320c923cc71248b316c88ecc451e9743ac6174f7d97fe3df27c2cbfd1f093e1e5fd8f86a1db2fdc7c750eb9f2643ac8768bf51e963012876d0ed182543ae8758c209e932f147a44f999786))) (q (q (ReplayFast.packedGroup 6 0x214ca3b54ada55a1eeaa55ccb51a4e330c68b8f6d295350cc68254a78cd6217c8bf5071a0e21edc3709010a94b259c8ea54a389563bcaa50c90f071a485aa4fc90f071a46caa4ec34f109a243aa4dc5050a063bbaa4cd1611282458aa4bcff30ec1525695687c923a9524e482850529015246333916ca91f1744a46c8bb11213d4e3558eeea60b4c147a98906a917242c8e9893923ad41b648292f120d952067298e4f29022412a44c039206151f6a3e890ca90f04ec47f548580664112a41cf9d222d4b3633484af23e53fae7f592cc9e0f3c1c48e54818cce4bc48f6547f8b8e226c448547da40626748c1547b8ba222e44485479804e425e483821d212d51de77e8ef2a8eb241c48681e9215551ce3619204a8e32264448546f89e2141c9b99464a8db2004a3354638d86518aa35c03911f551a627887d30f6d517ea2f9194a8cf1b7c971546591f2009c16491c4a8c71b1490b54619d2e4f4271ac2c9289538c67188e351239517e0138ef0a78f243477792af278d517695687c9240d516e7778fd50d861b7c9025451a8a22402a2cc6c10ec9427e4848f3322f6427c49b913728af13f447d4fed91f2118c7f654558ff2514e45b8890a6e713c427e937311f151462e390e09bbb3d346ee9160a46f040c91b890ca89f023c28088fa9d9b477c73e8ecd1de54c6e27b931aa89b244c9b0872122cd43ce8798173120542b62a090ac9faf22647eb81e91219512e48381e906ee470aa24c90703c64662a23c0dd01be2472a22ce291de1510e47e8377121a15c44339184a06b244c1ee9034a88300ec484543f83fe2422a1ecf811f164f3454e51c1920e47044b79196a8774ab491682b10f7d3cee69390e7249d4e668b78999229d48c60cf914f09e6023c47c5335a66a48c49cc5335921a48c468c928528064cd27c6cf71164a23fc47e8b1127023e345968b40a6cb48c49b25279a4624cd2926d231249948be91792789e3b3c749178f3a9ed748c47b5503fa45e40fa929cf7124a543be9af90eea1d73dc49af934121d631327c3d35f1f0d48fe7b89341247e2eb27c2d35f1f0949969af92649e4f3dc479354399ee23e32872d3411ee2439292acf7124a949169a0935f1ee2491464c529ba6823dc49af929a9f273dc49a08f92a47b3dc49a0923c9e974d047b8935f1e9631ca923d3411ee2491a920cf7126824902a1bd3411ee248fc5d34f7b9ee24d047bd4f839ee24d047c14f8b9ee24d047c54f819ee24d047c052399ee24d0491c8b80a4b7495c92d5259a4ae4962943d231250d41569189054a4a348c492850f1a46243c2873d23121cd49f678e927ca4f73c7493d4f6da45e3db278dd22f19923c6aa1acf1d19e950ce78e8cf6a04713a42768eee9ea73d4c811890aa863243477890a303ce46e2a17c90f285b044c8ce542b828a051c776542992ba464aa13d11b16be2da2a12c62f0c563bcaa11c9010b76187c7ba5421a3ce26bc8f1541f91fa48244ce90b2a83b256c8d5541b828224429dac7cd276950660ff876aa82f241c1378027232d3fae7f58900a82b244c2e888bb22e1504e2e88902a82313043b2540f920212b431690bea81b2ad42a48ab2a81703bc07690a6a81324142e8890520de1a0c4d18654a80f1fe496a918ea80b106c20e87baa807349c69490891a1e344aa00c6b11de54ffe47e845727fb19dc8c253fb9a3e4f4469053f9a6823dc45928f7aa7ef4ab415f87bca7eb46549f9c26b04da24729f8c7c90f6d4fbe23884551e554fb60988910a7d7310c4848c6518ce4fa689593e798964f966158c34a7c73c749178cfd121a310c4848c371896319c63c8c8d194232d46618f6d19ee34149ef8d0119ea40fc6608cb1193a322463b93e198c2318c8958c2b25314f7e9188d19272e4a1492890e727bb404c958d24f205e4f629b1d20b134a4462879c5c112014f5e4268351121d4e2e3338900a4af3dc492b938b16463d1c9eb90f2a7173c9c8794f47a7022c3a78ec91119de48cc6784f7195ae3dc456b8ad91e3a3d1c4804f1d820623f27b8c90d246e2b62918d23112214d069a08f71246a3c729a0c8fd26823dc49c588f908ce3c729a0c9071e3a00bc7b8535fa6be242c9a09363120d48be6668ccb27b648bc9588906a7b74e9c47c53d99b0a3e6a9ebcf8d24a94c8e991890aa7ab0e2c90b53d39d923afc3b453d190b2215c77953cf858a0b3448e53cd956a038455953cb921a241c35791df1d9e45aa9e4c2bd056d4f1e3549090a78b13dc27d8eeea6af242c9ab89069d833b347608762a6e3241c3e49370a7873b2475f876aa78322ec4649218a77f3b34760876aa77b15948c253bba2b639cc8aa532b9d8a4caa79ccf39095e47429dcc98b23e14ede2a28547123d4ed62579094a767240430e856f21954ec643293afa10a24329d6c1e127553b1e8968ec723014eae0fd91e4a7533b347608764a74f4e9c3f282cb120d4e9e3f1890aa74b38a41578ef0a74715342a5891ea3bb47748ef53a184e63bc29cfc06926894e761b8891ca73704f448253999a324a1499a93979a4e34a480c8d0d1a254e566898d22a7272cdc0b48b38a7232c94925538f821a46ca907c9010c3e12b4907538d920219c430d921ea1bb322479acc9d1961483e480920f133648427c0cf811e6a43729c5cf1d225e3dc29c4cc61270f30d46255385966e) (ReplayFast.packedGroup 6 0x48b49e6904b0f7e4fe47c98ff316d6484c3b3911922362dfc3ba863b175e2e5c7cc8bab2a963e5c6278c3527d6499c6258c7924da32349388ca129fe32d493f951b2952345c69390e720aa404c9bb902f22623dac6918d131a0250d46588c9d191231dc6308c5929c23a9484e55a592123e7480f547b91ae51eaad4c909263e56a4488931f00720e4448288d72b4956a648288fb2b4f235ca5c55a5a96a45e2ad1c9112736526c4849591116e201ca928900ab433c4ca50559f9e023e72acec06b29f545ee484917b126e3cca899cfa12265566e62b909d18b1566648483972b2f00e48bc5593ab26469aacac57b234d5646ac8890eab273c4c2bd88ff121e0e5c90b5591872e3f9a8bad0b107ba45d2974c13d11fd555e47c9557130a4ba2ac7c5530ab24142ac6cbb92a8a2eda92ad255164a2cb2ac5cd1f28ee34829a8d2af26a1562648685710d66561e8b589c121215616257931723e623f433481351209560e73f8ef2ab03153c2a88ef2aaff0adc16082b9123955f60fb91e4a07716ec2e385c91206244c1fa827d082640ea7f3c90f07ea3f9a99ec2f7267955ee8b787a3229d55e6a578f40aaef243490189b1231d55d609888feaae71724480557189ea13e4777556f921200e416c9178aadb056c0ab891caad712948ac55698ec226e43b15567991a349c6508d17196a546ca54556592161f3c8f150059e224012ab1c7271fbd55868938cb0aab723f422e955aa02b1dec80a555f9fd63f0aaaecfc51de61b043b5555b9cea507aaacc57923fd555e47c84ab0a82429292ec8a323f94986930925d17162e345c18b7712c62dd2aaac90d11324242aa9c7c90e321f02aa8c90111323a5a74ad1f11d2a47caaa7d00f229253644894edba1223b6c8c8527daa8647b27c3cc5718b244ac3858906a7eb241c85393f4a8672434816891f1146480aa83d507121948be91794329e373c6ca19527b9e3649ea7cbcf971f0d3c9e7938b44a4ab49545a35433a86649f27bed4331a0d3e167c2935f1efa30faaa6cf851875552e7c28c389edb33147b6554991920ff44815547a89e140447d5545aa8a240433e81a511f1551647e867b1201550ea2784ff11f54c46480890d11fa15c44338e972312432c7418ea92621543e72d950eaa2b36bca8a54fd9f8e53f2a74c6bf29d141c64d69070aa8323e406d94af2389549638c9524a7334e64482544d87ea5132a21c37f288554fe48985c7244950be45d8903116e4d84a17553d85da4eb28a6c4e50d0215148a6553b82622442985c37726154ace2e284a725654b7e488822125bd442e48783f522153ec67d8890c9e8336a47a05539a1620f92a8ec2272a3952f617f94bca6371c8c98d546d8e5a51b2a3bc35f28ed5086a10890aa83b507447f5429a8522442a9bc5bf094212ec8ac532fa65e241a97cd2f9120954d62e185650b22469a976d2ed120d4aa69548910a16f536485b887721693d669828f589ed34c147b4511da4a64472a99c7cd09ce1eeaa98c41d122144ce47d806b226554162df9504a6c74d8c481552f916e45a2a96c89b22cd54ae45d9166aa530bec77655278b8e4592a92c8d728fd548e85091e4aa431acc483551f916e243aa8ec2f92755546e6618f6caa1f543c48655198e2a130c7ee551791f200948e25515a5724eaaa89c463246a470aa88cec71de5543e96a856f240554362b491a6aa17243c42486c123fd5426455917eaa0f46e48df9237210a4612a68c90129a245b2a82c4a7297d3c8e16c82b69f3f1f347cf544fa89e3c8c47c55038d664c72a80c8fb226624d483154ffa45e49eaa75d089121d539ea7394eb1239500ea01912712155106a2088fea9fb1c947d1890b0fda1f343dd54fb91f644cc49b904aa07f32c4a1ad435198240faa7cc06b120553de33694eca2430874a639120a0f32cdc83c8b38a9eb03942a488faa07b23ec01c903ca5ff4bfc48154f391f23f4c4c290a4a9e33aac779540399520abc65553539b7636e455a8ab326a6039447c940d11f54f664868cfb1a023464942928720264f64817924f2806439aa77c8a722fd53b68a489ab23d94d0e65093431ed953ae62b94e518b153a697286a52409539e62c8c5704ea2422a72c27712114a8e9518f1ca563340c68c93df250a33ec94392a7202634a495854e38e4a1ed2a70cc5922561b8c48352b1a1ce4ac2a6fd46920e71b8483954dda7da23faa6dc13d11fd536620c88d91209535e070855711f142c68588900a9ab243c1a0810f1e59534e27584a30b7e52faa68c9a5217d533e7128ef0a99b240c5ba912929972dfc5ca53fd91fa118c9fe543d91f22a24a1e54c9a1ce4ce6a1993389e77345c79d54c78f92241a9dad3b5121542068408ffd123946ce90b8e1d23655316486856d2121530e6b78fcb1ad9530638f87231ddd52fe39184c522b152f614094bb83ba08649d55407921a2264a034f2981ba037c7948fb2a97313f4a5c539d86ea4e7288dcb9b22362dd45bf54b98e421fb489b54b791f219dca5954b5a45a1c8489b53f18e324fc2795c4571e5552ce47c87d308c647c2802c7cd0f6d417695687d32381431e68f8d21218e4172a12cb8b284a2e32a1fd43f200952c6483911712ce4652a29cfd528a5441e95687d30f9a241c883890aa46f48dc2b988fca95f02240458eeca8ef0d0c1ae890f1de2)) (q (ReplayFast.packedGroup 6 0x47b2b19d27129fd3dde25788ad1eed4e266218909120e30b48959388aad71314ab55631ac0a3bc2a70c71329c14f866218909186e312c9f051738fe245caafbc90d0d6257da924d36107ea45a2ac6d58d2c0e241a7b8c99122ad4d063f687c0a6bf1aacae94f1d9dfe3bcaac6d2232be24e9eb0393a71fa5580e4278851123d56be30f861d26454d9648983d707d648626e1cab326a6370c778526d898e230cab452a5921e343468992a4a49f493c817560f87ae0f6c48e55338e1e1fb4a99560dac1a583c93655c1ac1e570299ad60f1efa4cd49b295aea563583c9584f25ac1a3c94b01958d1e3a4d7c9a08f71249232fa7a4d60d2c1e3d229ecd60f27b158beb079334a7bf583c9ef53e3ac1e58349f153f9ac063c949fc562dac1e4d9293cd60f24f14a76b06929ca1d7580c792958d21d548fe7929603247d49beb06926ea083583482050e59e4a4392922d60d1e4a580cac69244a5373c94b01929a9f273c94b018f92a47b3c94b01923ca48f3c9492352419e4a580c92054379e4a580ca1b4f7b9e4a580c7bd4f839e4a3e0a7c0cf251f01419eb019066a473580c7929238a4b7580c92d5257ac06495c5ad8b72a027583c809502fac1e40bab15d60d18ed58a6b018b58ac4f580c5ab5625ac1a31e2908c4af0cd252e473c91f2a973241c334913f2972488a7bacf752421588e489921912c2457ab10c4e5215a145a949d2930c654cce30e9332ac3f01ac8b154b9abe24e9e9d391c2a423484490f90b129714c0648382bf26013d2eb01960d1e4a310c7a553ddac1e49449ee561da4023bfc9e8561b972e2d847c75619ac063c9492390671e8e3dea921d2431f2d372e6f58dcb299d585e1898317240d58569f88906ac271accae8561192261c64a96560fac1e243c6b688c51add583e6b695491add5836636872518dd582e5c2911aac133ac497088fea913522448452c987ba244c85892c9138a459ab03cfd3130e3f0a753cead1d4d581631181971205478e485870f0f9a478ab01cb4d21e62d3ab00c91106fe4b1aa13c90316ee2e0ca1355ff92260f7413e915eabfb244c209827d2069471e62b91c718b1575648995d5243537266e48ef0aacf32c4ab355fba952345aaf2ce611cba4b54429890d06ee5792afcd5f12385532e48085d7299557de4868849230557a616495e8abeb24340f48f1eabe748ec87755ef921a07a4af755f1a46a00bc47e55ef87ba46faaf6c4ef0fa61b843dc55eb83d24662af4c027049d579e486884928f957961ee81e905de46faaf1cb8b032a2e32a65cb5f171a2da4a6555e19e4a23ec54f93cd1f05577e3b289bf0ec54b7e48882ef08264b7a8fbc4f123ed55ce77794c1240950f679288fb153a50347c14f8b9e4a3e2ca1e4f2594e229cc792944f11f556c65b58b7f2b6143ce879957312095776aa58c4eabb70f74177903512c24862a64d51b299157665d186531741575e94684ceabab25dc85a55d38b86171477750c1921643044dd91e69f173e2c7c0940d153d574648587c920c147de3369148a04f409c4da91f6ab9f04ec0a08fc6ab9b4e748c94dc39b86372c88b55cb921a3bc40f38fe8a5ef13bc97b55c99f2e2e545d55567a86a34027ccc7cd1f31379e9038de723a53e6625787589f2f56347cb4f49ab1a49845c28f49173249945d7926b1f324104aa59271189e53fc632927f18f2559c93c50efab1a43baae3d58d1f31498eac69262ab8b56347a4529bab1a4a6a7a5d58d1e95570e27387d30f815706686890f1efa345c99a92851a0249e467e90891a4d41d63709074a91b1c84a4655bf88c623f299cc8f90fba118c8f9526d986a3144ade926718f249b46469271194253fc65a927f2a364ce493c55bd98a24faa7f2c9130e323f92addc8fb00724d32adcc91311ae1c848b853759732446c8949374ab6f3bf48515201a93a4f5c7785233a4662442ad5d5ab13824802adacb370b6e2ce2ad9d35b120156c65cb8b5f1f1d56be67d8d00ab5b4ec41bb916aa9e339eca789188ab571cf439c916aa4031cf439c9090a7630e049d88906a3f3243c8fc89c124014a966918d25211233f4952558b9a3e348442a958a9d4b315c62c8f152741538644b9454a6ef24444ac933c9c27384c47f5119a0e2174ca4d509fa41226248c454b9a3b648de91b8900a10b39747309322a987240425385cb22d94166332866f123d496695687c92601528ea51890aab5339a4a0f55a39e063bca869c6b121a647ea7d5c4ad1f5554ee4868f1f06ee37f66fe91be9c2b235c8089454a947528c7d553d5a7aa243a709c911077a36c46d58fc7050231fc4858e111c26385477d953b121224441e08e151c264b1c7088db11b563f1c140890b1df6568cad4890706ee243498f9591120a22dc3fc9525120154ee481953b12061c9492c83c1258e24443fc8807121a0ddc48395a929364cfa92cd2591136240292cd31f28f62412a9dc90f1a1e420ca5093152a763c4c08681510292053c48288fd164a2cdc46b85d124b24164a4d910f12014966ac683c1262a2e8479383c7169a2d6492c953b161e50e45968b4116ae2dbc9308f4916ea2e0c48189050ba2235c488838d11764b1c697872518de530c8938c95197a243467e8377210a406419f890718561f24ad494b924ca551c27888fb153e2424621909f22f229c447c8a891f66) (q (ReplayFast.packedGroup 6 0x3bca81bc993206d5cfe97294671ddd5cf68a08f22ae4f328c64e8cb52e4d5b8625596e0ac9b1fecb26573b9886242461b9709189630ac89596a0ae7316ec999921eae6f12bc33494d0ae6b3e54b67573382ee3f42b98c5050a06526c972972f8d5651ca980c90704424c02b96c5bb266617cab95c563234d5c9e93d8cb12e4d5ca644b947a9eff3aa47e24f919f223dfab93cf6d2cd14d2662794ff18ca4d24b34572591ae225ca465723a99a59dab90cab52b022acab8fcc2b2c9d5c764bc915e9eef24042e186691eed5c6e7c0924aae3312fc29f571798ca58a2b8acc95253d5c4e7e38fceada35b4464456ada9ce313c632962524e25ab297ecab525fa2acab56cc4b2c525a8465096acae2324045af91292d115c3e63f93e2ae1b30acb8451e18ff251ea9f3d3e72d41433e86791e0ae1722d48fe5173918245cab84d0ed2c56310c94c57079df2526a7bac7eb0fce24049a585bb114a263c7ba8fccae0b05dc93755d18f925744b81c98f23d159c66909670ae0301acb2356ffa9365412937c90303763ef2ab5c4e92ad55a8e64496a2acdb3df49ec8d172032349c942966cad333e8cb4c4f85850a4eaa8f5cef31f8a47aaabccdad1b5e55e2a74ce531caa53a2931d2631f095716ae28f84a4cb498c9324f89ab8a4992809d0131f113e468098f90ac4b58949375515ac4a323ab14d62519193c9e7939628a4ab4954b1455c79762571ab13cb432c4d5636ac688f89c2b1c8470a5507ad96541ab72d6e512255616ac288f8a57f43cc95f56a7ad4e2412888d111120958feb1f88f8abb7576c48950859cc64212a35c909245a1fb4a359068ab5756ac486533da67a2442a87ce5f2a1d36ae6d59514a96b0b64a5a56fdaa8a069ab6ad6d51209598e3fe9662ac0f581c47c52f78dc24bda813d027121d43be09d88fea29b453447d50578b9a1ff42bd90569eaf48dc7ab4f61a8823d827afd4411ebd5b6eb6d90eea37b46f4486566191f6511cb30891cad372ddca1395b1175e2eacae3969aa90b23ec06d9484adf743e47a65603ac063482b76c90d19f64224a54927f1a2e5bb2b7cc1f523c95bde7d98f4cadeb01b48b056f3996a546cb3954ef8fc253baa1bd43721dd5a8e65a8c9d2d455bc67f99498accf599c68f5699992a5a62b77c51f0d0e146c8808fdcac3f23eca7a961eaddb42247cb8d271ab659b2b75cba12ced5ba62dd86609bbf438c6ef919ca65b12f4996508b972a490aac7cd1f1a42214469090512b1e213c84556cfad9e56c2b73cc9519395b667e292d52db23bca7cbd01129c15a0e64a9682a47f48fc7cb52cda59a23e2b72c3dd1f46588a94ad2950d1d5a5665a9694a15f3f343e04f7191f642b47b890aea8b3230c9998fc528b15b8e65094ff196a546cb34cd0d121e243467d90892cd14cde93f9336adc31dd48f456dfa0ce3e52b25ce5f2c955b764568f98adb72d7ca1b56739a1a243c844881324fe33ecb395131a1ce44c2b6cc6c10d6247ea9a4d6252692546a79acf351ed93e367c69626adaf43b4b50562b98c658aab6ac4e50d065a9ab69d0f922dd58b6a54962cada330d4b5756cfad8e2e52817cab501ce2aca898d0551ed6404c8988f89205e3e6ab66cb372d215b2e48691bf129646e284ad0b107ba4252b35cab301d259aab64cf011d495b1e8948b76ad7b5af4ae0523ba47643bab62c6ef18555b0e5c58b8d2c630654b1856c183764582b38d27f2ce152660dd9498ad7f48b49a656bda1ba50d2b5dcb8b171a50940cb8195223d59be68b93df250a340467e90892cdd5ae65c58b8d032e06547ce51118d064442b5bcf7d1a2d5ad6af891f29ec751047b1523bad2248eab31c5bd2cc546f68dd897723795ace61689071212310c895964ead6323e425785450ce65632b4fcb1111fa23fc59293812d3d5abe62596a0ad5b32d4644951b193a3c6c81f9334ad572ebcae356a99a3e480469056a78b7619a48f74dcd9b9a533ab52cb412c4d51261349448ad47546c65894a9286a4f62b50cc612c555a7e9259066ad3b48b41598ed29e7732848098cb51f12546c7cd94a91e7640bab4dd54b1f2e5832b4ccc7f2c19599eb338d20a39f15e4425856f0c3a473ab4bd4ff2d2b546cb345683a4fe3284b415693a0ce2daab48d0671f1d3e1e62b8c591f0e1c1c48f568f9ed65a36898902ead1730dc62556899f1e57cab43cc612c563222b42cc5704e631629f0d3e12c55586e5b5961aad0752ac93c56819e06436ab3fd4a91ab659c2b0dcb75299a2dfcb0d567d991259ee6809679993a40fab3bcbab1f2d59d654388f911f62a74a068f92ace752a4b38cd172cdf349cb36d0e727b959ae075891ca7134e24b155241a48243bab34d27f29524cde99b9278accf0d741af8ef0accb347cb0e8d20acc715eca865661835e3d32b2fc56b0cce3a8c8c4845b1d52574c90f565da51e11bab2dd447209d5966a2394faacaf3ecca7d56558cce24027bac6631ee9594e77792b389864aca94dd29b1e964a74b28d12b1855593e94c929cac9b1a9ca39564b9cb23f1425f9046ac93241c15f91c2ac8f526447d55279226226ca9356459f664112b21c91304fa576a86fc901115a437ab20cb8b2c0a2e32b1fc45d0a86488ab1ed0f9233958ee8569222a8231dd4a08556b8b9e55aab1cc8b3123d58de48088ad0ae25342b1ad0f302e2) (ReplayFast.packedGroup 6 0x23ec01c91af0dbe5bfc83957dd91f212bc7f651af920e1f2438791df1da648b4a3597ab28224272bedc70f0cce5d34b11910b0b8e235ca4991ed0a06514ab4cd0731d99421627e9652ac8b2d7c92d979b02622c3ca1c925516da4984615931f17423e241c89193062e33f41858d1f062204eca0d8d2f120e54243e4870f224e240433393051cf646148c493fd246a116c5448f8b2f222da45c2911b2d56552cb228e0d0512573cbc19703210a32f46ec8ea926b6240c5bb921f16fe171c5ca8d5b243a59dcb4c83f51a195916615931f17422d7cbcd8131161e50e492a8b6d15123e2cbc88b69170a446cb55954b24b649847c4839123260c5c67e83110616241c3e4870f224e325448086672c8a1c3c27e96532566240cba696232216171cbed564591f62a7c01c93cd2c8a4fe465e9735188659dc62793eb24ce589493894ff235e5d34b11910b0b8e530cbed51af87225e146219193062e33f498f8ba1062a0c2c09d8d2f120e1f24615870f224e325448089032e2216ec84297392e764a6490f828f03c20a548e39515253a188cbc194af1942322c77b91c5196a32747d9951b1962058ca549435235e3404086962f121e356c44d97db91ae514ab22c8fb12024c1416c808d27925c0c8428f012c8a240aa84d3b123255c0e8248fc52e05421648085bb2e72487c73190850bca4122b29c5bb0d064b827d7cfaf2ca55e6e4808667260a0e444869789115a15c48b5909113823c6409897811cf63f143878edd21e6220c2dd979b1206479c88584ad27a13b7638791891dae39ec48088ad1d2e432ca7893d11dba3ad4762910b1206417c3f58fcd1f92234ca8457d9a1e64c7cbbb57d7a63e45ba7cbc1411f2d5f561c897831c1245e28eed1dd120d5f4e3338900afa3199c9cc5689ad124f8abe7c23729115f3647d9447123a06bca7d57cb80720e4416c97831c1245e2be4c3472f915eb6bc297ad203d5f261a59660af8f240c0dd9798af8b5e44be1cf472d49539647d803929ca09d4b30570191f6094cb808f9caf830fac086834b06755efe33f916eaf7b34bc87357bb846e1f24b4e9030ae63415c28190732e615ee6086949eaf6f04347b9c16328393d6622e92231cfe507a97ad2f5211e12aca794e1f85b25cf470f828f04663d647b98266ac37310c65e890f121a240c82b870f224e2dd467d8f8124a6495492b8d2f02622c3cbc893f916de2dacb0d92611706446cb3b96ab24c655349358c4f18ca589493894ff2cd2546c65a8ca12a2a5abc61a8c2d046e41cca358ed2af6b0afcb9e57b3a0f642ca905d20b242626ac48157318e1e415cb98507587e20fac853573f8a0a140cb9f55698e1e241c47d808d0ed655a43ba8ff322c2540487c81bb1f66240c78090750f623b32bd8c141027653f2bd7cea308ae4b927adc90d0ada212c8c84f739ee63d6abd6cf5b1eb23dce7b98202a6574cac779856d29e14c76483907326395eaea1f9178af53130c3b05075a5f241d43e057a7920e26ec38d8f1120e643f2bd2d5b518862ddc587943924aa33ec7c0979116de509cb55954b189e3194b12927129fe59a4a8d8cb519425454b578c352cee56c48338b2524953b6e48688632f261bac2c885671db6430c8c2918d25aa199486757a3a5aa4c2a73bc4610a7e39dc8c357a18ede2354469890d0d021904816931b0e7a51f2741c9070f923b4c36f913711aa2434431979325e2159c8618edb108a4b5423091871d061c1482c85a8af3f16ec97056d7adae5a8abcecc7f20fe0a4c14487671f963fc2799d43f1e655e6e149828922bd5e6648183f50226438aa16c90307ea50b2bcbc6672ba647b2bcacc43189d5e4e3e490730f795e4688e93912c4d3cc63418f30af1f3f54a39578d8f9241ccb4e56f791f6387cb7b564591f6387cb22578ba87e1d8270fce171c3e099aacec8fb01b25672bc4c86723253cb6796890eaf0f385c70f919a9e5b04341a08f2cae4b17449579724a6b315dc9ac57859c2e387c8bd5783a8363e5a973c8f909e219b4973963f25a95bd647d814102763bb48a096f4af03243472f8e630ada53c48b5577fa13a52227cbc13b1dd9593643188970f92235ca2a85d50ba641cc8c0964d08b63e5abbec2ef2325433e2da907b1cfe3a0c88090ceaef7171c3339776ae6b2d7c5b4973512015de68b389c522c95dde8f6899522dd49f60d0927caeeb19a4bb9c4f123d95cdeb9b8900aee32e54ae34f639f023e2c54f96d515115976b2e8f62aedf23e422f854323e14b7696e8902aedb117c8f8576b9226235cb08510da21a2442bb4c8f915125782bb3cc652c495d96af9912912015d8e816882aaec324047c991292be55486a909180aebf26648b7575d9d4a3bfcacd56a399f658a4650927529fe5a8abadd67723d72da4a6655afab5e47aab57c909188644acb5751778ba245da7c2c2251f093e6e400949aae232dd4b888902a027404c7cd5759a1624122babd4af1f66412abaacff32c8d5d4e93f8c8924f2328ca55575191ae22dca9287b7100e2014a4d574fa1e6171c90d574da162226cb11566bacd62ad2b63d2432d8e48faba5d5c724c53a6674c8ecd20c13cd66448f352cd15d266588f6cac030884b004f23811a3c8aba3c7c925661fb48398ed2ae8b553462756c9ad92566a846c17721193a063ba8e80ae873bdc85057419d52))))) (q (q (q (ReplayFast.packedGroup 6 0x546c6588f1b286a3df49ef8d0119fa0c3c45697632215567e47d81bb00721c3c20a88d9120204c409d8f97295e3f8c9fa806d115a53ecb2390bf1f6648b47f5810b1f7a42328f4c70f11b2199c47c84af0f9a13c4bba95331fa647a4aa78f9f23e616ec47d877121f248b4a35845d120600e4acf9312aa0b140ca824eb391f602247cb568990c2216c915559fac3e567aa65d2531202175c5c685710b762ddc2e38d5b174232f48938c9516be2c9469793ed165a2c3c62197c52496313ca6590672cee5a22accc1e503be25a420a88d908222404333927d27325ddc8f690f90a06050489d95990ae215949fa813b1dd956660a090f903ca077c90f8fe3227a3bb29fac8fb00725674207841100da05dca7d964701ba037c7d9978d27ea042cacc908c9fc723ec036817729f63ecc0ca8fe2a27723ec01c89010cce0e4496b913d246e15c4776806d29f6037406f8fb3021644ea888d6ff2d3207a463f912b2f36104c3878415174232f446c9127192a2d7c92d89010cce240c5ba91290b763d8c888925f2eea524c8f69253164a23ec54f8a890a0649545968039279a2db4be2961917065cd4b8893752b8e59dc931954d186e49a4ade90412c5249c46508cb52a363c6c75988fb0e1e199cbe797bb2f1a1bac9f693bc9d6730b487696a11912327465894351efa04c4a2c85710aca33f47778d011a5e5e7668c9285272e4f7c8738d5b20aa22eca3f880520264e54b475699adfe5e6c209870f11b224049828391120e1f24bee8e0d11f600e4bc2969910ba2624098979d120606ec75996730b861714839978d1da645e4b238e09224a3e5ab4cd79b2dfe5a641c8979b08261c3c48388d91c1a23ec48096ff082a199c2dd927d273247b487c85032efe236438789071c1a23ec01c97dd260a15ac2b290732f1a46bcb7b8fcb2db95dfe0989458ad335a6448156738826241c38789012ba21dd446c8e0d11f606ec01c97dd0f921054333927d23da567428196730ad61594839978d2efe4772b39c901243e482475497031dfa16dc778810b28395e7646c84130e1e241c70688fb12024a5cbee87c9081e105420886670b7648ac93e939923da159433f850320e65e348ee8ed329123f3478594e4ad332364209870f120e383447d81bb00722404bee87c9082a4c141c881311d6657443ba96990b861714839978d0f6e3b34aa38f012ded5a663ba89070f92240433391ed0a063dfc2b585652d313dfe90f91891cf63dfa759c28903c20a548468f96adbb230c79656ffaf36104c387841511b224043339305121a22b4b7f96dd10c2216c759890d260a5e6cb7f96dd10c630b420a8ba116be496c9f68b0f287249545b692611f1244ac20989010ae2218442d922b2f3a2a7c7c09791284e5aacaa59269120623ec0dd8b7710ce04ec69788ad0e1e32f420788d90822449c64a93cd2ce643cc2e38d5b2dae3e04bc88901121a22b43878cbd224e325498281dd18fe4ed48208a8927f25cd4b3b8c352b7a5abcb5156d79f2e52bc036959d2af253ec63f93b501ba037c8208a8927ea47349fc83b72e6a438cb3b8149186a2c9459b95bd286e5b5ab39c90116be104c20a912b121a15c4430885b24565e7447d93cd10c630b45d0925b287249545b692611f122a7c7c09791284e5aacaa59269120606ec43388ad19f632f420788d90822449c64a8667072249f4bba949323da487c86f959d15123fac9fc97352cee30d4ade962524e253fcb3985031df6526c72b890d1a5e4c1470481dd2b2231fc70a92e52c52356ca3e9535194220ccb7956739f2e01b40bb908d29f60edc95a90e323463ecc7ce81490332388cb394eb391f212bc7cc87cd09e23f4c3b9954f1f3e3acc7e653f5920602ac05493f5212e064c7f15673a35a511abcecb77121a218c6168ba124b650e492a8b6d24c23e24697885b19f61c3c65e88d9224e325433387ed2a6613f4bbb92bf1512553c3dd85c71f1643e434086871f92356c6219791217a49ac5b4942716fe5aac5ca954b2cee313c61a8c652d5e5894a8a92712d463284a7f979d196a3fcca8d9799295259cc6869670a4571c3c48086670b764e349cc921f0d0a17e431085f722023f343b356dd920224342b888ad0e1e103c2088667072245ac84889c1121e4fb48c497811cf646147e292352dba3b7447c85bb1206442c1a693d12c3a12b4740803504de05a48d4922b0f9203cc07a93f4adff4c141c88131278138363f684fd226d4f064808907121a22b443195890ae245ac38787c91d02199cbc08e7b230a53c47e2845b27963b74b22c6df2ba55e6e1c8979b2c8a25a48c95599a1c63f8c1d48e031bf646da96bc9010b7645bc2fd921ea27744eca0e960f25ad3ef67808dd51bb21c3c4808e7b28b23f147de90e31fc6243c1d48fcb1c0637ecaae91b7095a22b486054599cf6398a9cac90f1a1e40649ca4e638e1e24042dd9739243e45bc73187710bee17e4aef876728b250fc9169599121d3aae73d91892aba3aac75485ad220247f448f56459e32240448397dd0722241ca8487c90e1e240498296450ad615949e08e0d05125e0cae88ef70eea5a629e0c9012c8a15942b5979b0722464c188830b263e241ca8493052fb6240c9e090852dfe0e4448395090f921c3c98293c1210a23ec01c82d9011a5f2cbd593c91dee5044b4c95d0adff) (ReplayFast.packedGroup 6 0x2e0c5cc97dd11f64f34a348a8921ca5f145b494cd2b8e552c92d926124ca310c627926722421414aa395050b7600e49169127192a32f43338ba122de59dc59290f9186a4facb0c96471e9a3774b12971101b63ecc1b58d2f1f2e49c4b9d8dd51ba654546508cb52a363c6caea97512e62356c81a970eabab08a410e89070f92426c3878ed30fda23ec01c922d1886449c64a82ef0722243caea8f2d021a428cb9283ab235637e48db557b845234bc46b88d3043a30ac92d89070f92426c3878ed30fda2a7c7c0925324aa2db4930890322522dd45c18b9924ca16ec47d80390fd648b46219127192a4774bee8667174255ecb558b2521f219fcaa58b2d2c8e313cbe28ff324ce2da4a669677186a57544618f1727523e5c6ea8dd3206a5744989870922015756b238d5b11f60bbc1148cbd121e43bc8a194af1baa374c7a690352baa4d948af80dd18fe0fc41ed96aca6e3241c3e489010cce4c1448688ad0ae2218cac493cb22d642449b892332e72240c88593d10e1e3a02bd2ce0922f14b9e80c8d229f93063c9f9575f827a5d7c9705729a6120afc15b4e1f91ae588c8428902aa1f2434bc488ad0ae2561abcdcb5f24b62404333930507223254893979b2466383c17b82ef12f6243c686890d19f642244568571212251f4a87886310c234bc09e81311e323e5c4838c2d17422c3c77b912b287249545b692611f12387c65e870f2e52387c387979b05de2434480857124664c1445690911e3204f417b890f28fa211c42d86670fda13f47e4979b05ee243c177890d24664c1448088ad28fa387c3878e0f12f60e442b890911f2e4214481817716ee4b9c65e8863185a04f45d08b5f24b604c4587943924aa2db49308f89120e34bc8448cfb1a1a449c64a88d71ab65e9401c806d2af231fc9da8a891f165e445b4942716fe5aacaa5960d2cee2e54b5c97acaf4b243c486870f2c964c14456947d0ae2424446b8d5b25aa32f4431890722562c3c6168d2f224e325454e8f812f22509cb55954b24d25e927e4d1491f921eeab94c8fb153e3e04bc88b69170a446cb55954b2e5205dc03696ff121a24042b88f19027a199c2dd92d7243e26642fd979eadff5bfc45690890cce23544cc88d71ab65a6447c87cd25e95bfeb7f8d5b2d3223e47cc84f123d15ca63878cbd121a24042b89305115a42444318c2d120e243c697908919f63434893866712065334b1b97372e5259dc47c8a891ab658349e68c7f0e8e586a8f4cf591f895bfe2e394e0ad333e04bc893cd2af231fc9da969b15124fe27e4c6810d0e3f2270fd79b05de2434480857124664c14456909110c6241c4bd839110b62184a3e82f7121e0c1470795cf1c3e1c3c7cb8ef71e3204f442388ad0cce13f484292e72c96240c98492d502ee5a6427e870f1e3223543d8947327de3bbcae9953525c220c441786812dfd5a668a486810d0e44047e490472d32418270fc8fb0072387ab4ccff31e815bfe8809064af373c64bcd841508262404333930507225bfcb4c912b03d225a40ef81e518fe47a4888959921e616ec2e185c527ea24042dd8b771206171c6ad85c303d231fc3878ba1197a23648938c9516be496c33387ed2a6613f4ba38a892a9e30b45928d2f27da3e2c3408687161e494c6219791249649545b78b69284e49845bf96ab24ca552c9358c4f208231949389629194232d4a8d8f1b22761c3c3dd87cb260a0c3c456885b1026442c880910323ce22cc2ec925ca27733f4a5493df1a0250d46588c9d19125abc61a96772e6a2e5483390bd166e2ce42dc9102a7eb050475993f50ae2240c47d81bb120222b409d8eed295e3f8c03690bf29f63fac7d9908d02160edc87153f5920623ec0dd81e503be25a438793f51f2d5666387841511b21044480866724fa4e64bbb91ed21f2140c0a0959922763e5c7f1921f103615949fa559996be236420a841312025dd45448f8b24a649545b686672eee2a7c47d93cd21ca5f145b48b852236496c9308ba12d56498c0a091ed0a06524c895870f197a449c64a890316ea53348949677164a04c4aa69619161e49a4b889041186e49c4ade9629194232d4a8d8f1b2b32206c2b2859b19fa3bbc59c94a921d65a846448c9d196250d46808d2f2f395666480841508262c94333939922522364bbb88fb279a47b42818a9f2eea2a24a49927d0e1e2e8465e9127192a2d7c731921f1dfa56d42fa90eb2d42322464e8cb1286a3df4acc88d90cce3be4a9a8eed101634bc67e8d0127be356c7df83c107720f0c40391cd1e5a019c77855999dde5a2467e8d011a5e5e72888d6ff2d3207a463f912b2f36104c3878415174232f446c9127192a2d7c92d8901260a4444acc85bb16ee567c2b8856b0bba175c2ed8cfd276a2e3486092ab1512497c7e28c2d1f1656d47c4925324aa2db45c18b992d56552c934904124e253fca65559f92025e6c209870f2dfe5a6488895990b8a170c2dd81e503be25a40f484150cce2d7c98283912b3e16ec5bb85c71ab6170c0f48c7f22561c3c5d08cbd11b2449c64a925b0cce4c143f6953309fa5d1c544954f1e421eec6168d2f27da3e2c34086870f861f2c9568b0f230a494c6219791246a39a492a8b6f16d2509c97695d324c22dfcb5592652d723af4aa5926b172a5e54820967718ca49c461a96292d5e32846448cb5193a)) (q (ReplayFast.packedGroup 6 0x588cb2190b126ae2404333965f1de64fbc73d85651f5d597eb2f8900a80b23ec11488d90722573c09d81312326554c78c87ad0f4a235446988d72f365e9485d9623121e42c4189964b280a4c2499d8eab0cce2402755ceab1cf615c44804eab9d563f2c90d90f326225214b6c540587221ec43d688d904523c64aa9813111ae573c3d297a52c465e6c85d890f23260c4c47d9405057e42c44cc82b705ae385cbc0866712015e06bc09623216242ec48791e504a62404ac49443246a4702bc0d7831dee05dc7ed92e524364fbc1f6937f1e025e0475186b3246a115c8e08f9d2816016c8e24e1791b208a41c895cf0f5a3c64aa9813111ae5e94b11979b2176243c8c9831311f6592c85895f71c2e199c4804e179cf615c44804eaba0ca4dfc3b7856d231216ac7555405920e1acc9e057a591f6240c8428900aa07241c3ee9503120d50464619410aaa74ec48c95139a87e55ba83bc8f902623d6283ec90d25f657daa94c901293f22b4ac45157a30a240448688ad2186424476586ab29e212fc74b84ad0c821944ae990bf1cca3a6c8ab5485920215ac8c48ea9243d587673d961ca17736acb998f96a23308a46d597331f2d51362bd9534abef243496a918f2bee40828b4d3ff1ddd5d469f990a7233158ee47c866d2c755e6ebcd89132ea208a438c909b043a241c3e48ed3245a235c91088fb27e2140c282954328d223e49829169289a244c46b93f10a0614143e4871924660ba448788b72f1e446485d544d9202171c44d97792a56243c481944d022606eca42959d2146527a8b4c9130e3224347fd8897255e55cc3af91689fcb244c2e388d71fc9562648688632b115de648985c711365de28a8d153132a4542abdd4f529653fee48688630ace200c7fd57519e325d42707c1bb120554ae48985d12a555dae7f98768aea35d44bb588f92f36244c70785c71201383e27892d2af57408c969553f82c63bc2ba8d79b11ae244a7ddc1bb1f755daebcd89130e265dac45b97512a5a2402704c06d209d388e9c295b52ab95d4646b8912aed75e6c489871311ae5dac919952712015daebb5975111f65e6c48988d7121e1c4c1c88e231202171c44d952d289a48a4704953f121a3cb47d9910f11f600e4aa3904f00da3e5aa9fc91311ae549c2e3953f1006526c8875751af36244c46b890f2ea20e44bd582e912d2240448994292ef55eaebd587ed2f36244c46b84fd1e42243cba887130722243448086670b8e4acca93977b25a24abca148e6928854806a0580f524015eae487976b2f36244c389839102825eac47d803903760b64b23806d11ae383c480952d2af648a2707ce0f2a515eaebcd89132f56240498a977aaf575e6c46b8912aea35e6c48987132ea22364bd592332a4e2402bd9c76f1f8a1184bd957ab920e5eac47c87dd0cda118c83e975111b25e6c489871320ee5e6c48997ab11f20e44bb59751227223ec01c8713120e1f74aa981bb2f4a5bd283bd4df09e24ba483b5553a45a0b6480e5139920e23e43ee866d08c641f446c87131c1a44e4272841b20ee553c28f90732aa55eaeba888d92f36244c38997ab116e54b448057abaf5623ec01c94052ea22364bb5979b12261c4c1c8890f1c46240433385c7113649f48b3944d24523cb47048fb32baa413aa96c9130b8e54b2bd5d75111b2241cbcd89130e26383420d84fd0fda554c37086df2f2e2402bc6c15f12393ceea8a8f3aabab01b47cb5405aea22364483979b12261c4c9828391121a218c3e490fd280a23ec01c95d50ba65e32aead305120e243443187c921fa0e44aea578d8baa4044bc692af2f56519aa02c7c92f362364489871309fa1fb4a0295530dbe5e5c4804e239c46385c8905751920e5dacbcd89130e264c141c8975111f219b43ee846320fa235c27891872466383cbb788fb007206eca5a90711226235c48387dd112e4c742e99164a0e32434174890f116e56e4b7a9070a30f13c446b950921fa435480892d2aedf48cc48388f908c61f7433689130e2644e4272976f0a8a151c8c382e9121e22dc09e8131201e1a1c28f851b26fe3f74751877310d2217448f5187920e118c3ee890d112e218ca3e94c5230e3b3c8565751920e5dacbcd89130e26235cba8964d2466549c480564d91f6241c3e4979b12261c4c98283912a1243f4b26890d23260c2c1b883752cb622dc9718039120e1f2446b8805100e3f54a4d8ef71f425f52971d5b90ba61754808907328e5596e1c8813b11f600e4487912102263824a4f9783295e0fbc1fd806d2cb5593698289070f92542487e891311ae1c4cb268897121e044caea85d30baa404483992af25c64924a3150fd920e1b8487e57519226235c27e87ed2aa61b8436f9011221e2402aeac9130e26225c8b29167255e48a477b957b9c123e5ab10cea32c414486487811323615daebcd8913120622ec2e8976b1201382eb699160a01f19b4272900ea6e3165c90f97392f0f1c049a5579b9e325e6c114821d120e1f2484d870f1da61fb447d8039245a2404bee97870376591c892913d22855e1ebcd836d07225e6c114870f043a241c3e4909b1da648b43f688fb00725e1c9b88e0b22420e44bcd821d21364dc44808e0b16be4c1409e957aa24304f410e8c2b1202240c8948b5f0452241c3e4909b0e1e3b4c3f68a9f1f02494c92a8b6d16ea) (ReplayFast.packedGroup 6 0x56440898e331c2207e4bc18ef71baa37646e8926f1f6a3ddc8d2921d11f643e40de81ad11f2380c7218e45229e2474a9c85c307ce0fa4ba38f6f2516241c1b096fd058e48048e54edb9886313aa00c90d28023b6c10e9529120d3b6ea00890d11b20e4478c955302623b6caab88f9120215c4a8784af27fe1aacac155579db6555c54f8f8124a6495492b940511b20e440988b0f2f222dbc93093151742554c78c890d2802422447d8cfb224e325469788d71ab6244c65e979b12022d7c2b888ad2a1e56245b48e7b230a46243588907185a2e1488d92352e7250947c496ab12062ddcaa590bb2c462dfc6868b952cee583463f8291052e1cec3a591c1211a437c85f82712f065d3c754933b1f965b6474895de9db7199c4805401921a501438788d712260e44a00909b043a531c483878910c61acc73e89010cce15c44568e81279645acb9c8edaa8035e6c46c890f11ae244c1c890bb12064ddc8c995531e322434a0089010ae222b42dd8e7b21a53b6e9e8910b1205434e7bf93112e723b74869536f961e2a7c7c08b2524955ca648689012c6e15c445684ad21863b2ca7854018cce2402aabd4050e1e235c48988d907221fb4a6395532aae04c4487964b28023f2cbcd88d9280a235c48687ed0e1e531caab890f2e524224b258d0d072204c498a8ba12326554c78c9127192a34bc6ad899911aa234c65e8e2326de3b6c4838c2d22b618f499c92e52f6a421448057b5964a5ed463f89012a1e510c3a1972ea67304c448695f71cf615c4480515ba80a234c46a89990fda23641c8870f298e04c4aab890f2c965e6c9b78edb185a388c48690891a1a4c545d095531e32449c64a8d2f11ae356c65e915b25ca4ce43338900a673453c3418b252f6a31fc48090df0e96543a8add4050fda23641c8870f298e04c4aab890f2c962434b9495531e3257dc8ad86671201456e73d85711201500678c890d2436240487986670ae2543ca428e7b28015cbe7348ed2af6b2c3ca1c9255165a5a945b7942724ae49849328cfb121a5a6c833924b12023e2c2b893ff15115ca645689009db7243438787c90d665e4c76987fd1db63a0a9b7cef709864dbcbc15557a80a236438787ed298e235c489979b2176240c8428900a98f426c10e94c71da547f66218f48a80b501446b8912a80b573ca0282ef121a0bdc4878305060648cc3d6879b0f4a1ec44cc88d511a623648fe940505de243417b890f060a0c0c91987ad0f4a1ec44cc88d511a608a446c979b2612555c9d8899d10c6216c0988f191f2e241cb2491092e525ed491a825304e2095c47d964b2e5e456c4818177273e569478096d927de4ce47f991cd12023fac3339582aaaf5014182830326120bbc48682f7121e48cc3d6879b0f6208a446c955705b25ed49e489070d663d6c97d8e98aaaf1ec43d6940524660bdc48782ef121a5cbcaab81412e864bc2aabd40505de04c49199156a3fb23e433692f5026247f49d8886310b63c6447c890f121a19b497a950304525e6c1c8972f2aae00e416c973d22720aec9ab956512014d5e9ab890f2ad6230caac555791f219b44868f59121e4bd447d9557204a0aecab28900a3fb0bbc4869233218615b41c8822905de243409882f7121e0c0c919972f23fa23e4336963f2aae41f28fec8fb00720b6489c956b120606ecb7a556591f25ac445684af22025592812c8f90cda544c8cc9025283e09c42a293b72db2440445088b31d5247f2ab5c8f90cda55ac461941125e23d64aae533991f64eec82386812201456e47d8683098e456c82387730ede3ae482c9208a2af23ec48689010cce15c48ab5325a64a241aa02c22911b226643d887a50f361eb41c89553280a3c6447c866d02624ce496f890d1f0a5e0c77b95cf027641dcb9e82bb1eed41de77b88d907223c644cc88f90cda243483b81312aa6235cbcd88fb2f4a555c85d890f1fb641f4bd7937e9eef24047bb8571115a4ffc7a993b49f0b3c6409888f90cda4ce496f890d1df62404257857127fe560eae990dea67323e4483933908c652cc2558ea321663b1cac154058452236446b88d311aa26643d887a50f361eb41c89553263e464ca028f852f06573c79193f7120e0ae415e808d05b200e40988faf120e3c6435989012782199c2b895d106263dfc879915e9f5f24344808faf11b2464c1b88e471332387cb2983d712064b0c846806d2de13ebe9ab89010cce04c478c85bb290a5ecc89c905ea6af240c0dd96f4ade302ac06b4f858452573c79193f7120e0b6401c81311e325e6c77d8f852676243cb78979b045247940fa933b120e0e4478c86b326ae0c4c7d792191f9655a29abc9070d664f02b78c90d1f5e2404b2f86672f66417c7ee96f112055ece3b997b2a80b4c7c5d0822911b20e440988b0f2872495492b8a9d1f025e445b79261280a243496f8c2b1f12241c8c9837506e233f447d95cf0276554c78c8d2f11ae356c3d6879b0f4a1ec44cc979b192a449c7d7978312022d7c70f965321620f5c18483dd12062ddca1393571a3e31fc85d81772d56343490d954b07e64bf4b108a8927f256c47c79677186a56f4628962924ce32848209277196a49ec93f92791a4e345ca548f6d1962327464497092be63ff484082d3261255fab10c667095e118cb104faf920e08a477d8f852676243cb25926d1206))) (q (q (ReplayFast.packedGroup 6 0x461473d91890d5648d48e082712c965b64afb92d5290a16b475485ab0ffa4b9479d90bf2ae239a47e395ab0e825d3c8bf8fcb24ba42ba83ed301120e24342b8907d27625924884813d246a095c7ce9149283e042c0b190f9283941f673d907cafaf38cc48086671e325f5a88cd79b1226104c719890f1e32446448086672fad446648195cf22315f6648089130826243445686671c6656244878f192fb25f5c48195cf1fa15f5e34185bb2fad3d6e8209270a9df2184a7755059a1a0cac6875503a0825a8a996c37304da44229fbc1411c663cec9fb5215a45a0b647904f3b9b5a36c4bc15391857e4e429fbcf2127ee4e467e38f22a0b30afcae78f22a71f43bca5757c9921e5f249c75173837e43d2936c7cb0fda1c3c486868320ae131c461926d208e3f7c398873325e251f4422882d22e64162832cba12f22449c64a90651c4620dc9c88d0d2cee49fc61a92872d5e3cea7d8d791121a24049c88571115a4e14ada8fb11de540de3a2874328f94e465bb95b12722419a756cead206e4852a02c70f1c1938ce719909b280a235c489932d05de243410e950311f25414481830522860bdc48792330e1e531c91691251eb64eec01c94989c67235c489932d05de243417b890f2466266446a88d31202199c4568e3311f21f3425792cd25ea437c22b935fa6be51f2af0c4a721bd38cea828b7716be501446c88d712264cb417b890f12020bbc48688ad2b12241c0988b0f287249545b68b8324b649848958c2d0ae23edc4818cfb1a1a48cc6978d5b197a5e6c64a91271c6605049e690a11dee05dc036957918fe57849d89109027a5ae45d08b991f125aacaa59269208249c4a7f96692a3632d465096291db63192af0cc7f0e1e449c64a8b7716be2c3ca1c925516da2e0c92d9261120224344569589185a15c4333908919f634bc46b8d5b11b2430c84886ab25e239eca788f77284a592c74b8a8917322a7caf0936f2bb2439493296272d3538cea02870f224e32545af925b11b2235c489932d05ee243c48082ef121a22b4ac4890702622c3ca1c925516da49848958c2d0ae23edca828b77120633ec9198d2f1ab632f4bcd88fb153a592c9598f812f22509c5b4926516fe38cc9d89109027a5ae45d08b952d5659dcaa58c3524d256f4b12927129fe59a4a8d8cb5164a328492595152d4243b4af98f8f20ce4e14ada8ef29c67243448088ad0ae2424471991569eb7243448388630d663d6c3e4870f13321fb4b258e832a32130cbd08fc51ef239da7f0c6670ae246229c6c90d0ada212c86153bb921a241c43186b31eb623ec4cc964b0fda3a0ca8c84c31f8a5e849dd55058e1e235c489932d05de243417b890f11aa234ca82885b133a3c6448086670b765d7c9c6921f220218842fb8fcd1fb941667ee8fdf0ee61dbc8808eef20b23f84ad4550591ae244c99682ef121a48cc09889010cce15c445695052e524244719c6ab25e139f648387c912021f9ca828e7ca3031c3c3f69792a65b5014387932d043a531c483922d0fda23ec01c89012fba4604996821d120e501448097dd0cce1c3ca6387ed11f600e43f3922d044e38cc46a88d32f3616eca9493b110c621747ba934b02763c64baf920f243e52bc87c867f246e15ac6ee8fcd220246eca3b970aaa532404a0295050b764cb410e89072fba199c46c8e3302621c3ca6387ed0fce1e24916909b11ae266446a88d31cfa5214993813b11f600e410e8907044e244c8a194af2a525d646ea9368a303240c0dd964700da44f48a15369a69a4da273ec9010b76199c48392f10d4e39f48c0937123bd5d668af90352eb14c9e9938906aa5305ec6e99369a29e43e4b23532d9c665014387899911aa234c46b88d907223c64aa99193283604c41bb813b120e1f2448097dd265a38cc1c888d9280a464c1bb890712025f743338999027604c498a95531e32235c48988d511a616ec8429485229e23ecbd990f900724da4916946b2c8e45e47f9943f1c32577c7e588c31e5a243c7d981fb2a514da648095050b76199c38797930aca39ec90f97390bf217dc761532d92065b94996922d0f3e1fb4a3588fb007206ec8bc964700da5e0c77d8e112cbe5d34824870d26d14cb648086670f921c3c76986e10dbe574cb2f97b32ba21b9c85991852c121594bc984a7265a508499188a5219d54a6a578f4ca803241c751909d225938ce4868e3328020874a948906a80338cca008cfb121a50143879127192a34bc46b8d5b122632f446c83911e32554c98a941b174204c409d8b0f1f4650e463f925524ae24045af86670ae222b4a87958916da39ec3588907185a4984b9c942522563e245bb8b8317325aacaa59269208249c4a7f94a31202199c7bb84af0b8a437aa51ca891f165e445b48b7f172a59dc61a95bd2c52328465a951b295258bc680943519623274b578c88a6df2a7c47d8b0f0e1e4dbc9e693f920ce2a249c287cd294538cea00890d280a1c3c719909b043a531ca81922d0fda23e447d80391ba250143878e33298e087484d890d120e218c3c490d3264a24042b888ad1bb1374648181bb2c8e375487791429bb34f2cb9c50d38cce2402719c90f28022434a02870f11ae244c4cc88d907223c64aa99193262a506c9bb813b1f4624043338571230a48d47198e7b121a240445685bb21a538ce48183f52216) (ReplayFast.packedGroup 6 0x1b4483912b185a0bdc686830512f6356c9c891092af232f4b5c8c9518fe449c8fe558d91f212bc3e684f1217e56348f992111d36115c96a935ea42b5f64b518901121a22b417b890f2b12241cafb813d06063e5c77b885b10c24ec42b886671c665e6c90f910f2ebe5dd4a49954321f223e48848269242a4b5c7f152159d5e240c2fb90570bf21a147778f1126961f9c88086c30ed957de91997d911f600e44868901115a15c43338e3321221aacafb85bb0b86574c4818ef503764284036949b026246149ff8e69242957de4868901115a48cc2b882f7121e199c74b81312bed485647c92152c8d5a8e6ad97d912022434719979b07225a8c9d8886310c2216cbc496ed1a5e4c7c9f684130822103c87985bb0b862e84b0e94b8ad47356cb5197d911f600e448689010ae2199c7198391226643cc2dd85c30b8a240c0dd97a71dae104c9f6918523123adc972850527fe39a490a8f2111f2591c7b9806b1eb13b5e1c889012fb2356cb5191330b8617142dd89032f4e23ec0dd90f3007224342b886671c6604c48c291891dae4b9473393ff1cd2485447c964700d63dcc3878f5927ed3b5e4818391121e3f9c1fa811303f63ed47cb4eb792060e444878fe7022607ec9378f969eb33e74a354f7382163dcabd3c90d115a15c448386b32b121f24839916b2f4e442c9928e8127a144ce4868901115a15c433383911d2e4fb473d94851de61ac48b589c11dbb24044568e9729e23b4476e56a3afb224044868e332f360e4495993b110c6218442d97891a5e4c7c9f684130822103c5d096ed21e616ec2e1961d297323ec48181bb16ee32f4483890d120222b42b8866716be3254a5c8cfb224e30b492d8a9f1f02494c92a8b6d24c23e24483912b161e5e445b48b8522365aacaa592691886313c632962524e253fc5bf88fb037624349e691092d722e54b3b8c352d5e5454b518ca118fe32d4164951b238652a491a93d9283e50d46588b25193a492c64596b32be63e3c83393f9166e2a240b187cd015a028c8998f9ca97323e4a5c8f59095e3e7c85f8eb728d63f3474d82710c6218a4b6c942d121d587647d89030376241caa184f1293623e477d932d221256747cb826b1f3a01b408590e307da5f32b76c90d10c630b45af925b2fb22a7c7c0925324aa2db4930931f17423e24483912b07224fb4587979116d22e1488d96ab2a9649a4bc493b11a5e216c43088fb120215c43338e332f36487c93e93992eea524c87c88f915124f3488493f92e6a59dc61a95bd2c4a09a42098cbd174244ac48689010ae22d7c67d8e33192a48ac893890316ee3f8c93896b91f1e3e5ca7f95f31df643b4b5095152d46328463f8cb5297a546c4878d0d2dd94ace387890d120222b42b886671c6642448618ecb0d564accb0e85c32ba6526c9f68901230a4624a788e691dae503c2568f210f6e42fc3f587e70f964962b0ec90d120222b42b88ecb2186199c74b93ed29e14966313891ea567243448088ad0ae2424435989070d563b2c86197d911f6199c209813129e23a5cae993ff20b223e2beccf1912025f64719813d2ef55ba634196e8afb3356c489890116be38ccbcd8c952fb232f4a9984fd0e1e50143f688f915124acc3dd8f211f1649649298b0f24aa5e445b68b692c3a48cc4bd82f7121e3434b25926d1206310c78c890d21125e6c92c87cb0f86241c8958c2d120213f48938b5f24b622b42b8866719f638cc69795f72762442409e96b9174245247a486810d0e31fc8169036ac3b38ccbec9405185a2d7c92d953315123e2c929925516da4984bcd88f909fa1c3c3f687bb24b22c3cbc88b69170a446c93292ad282e1f2c3e1890722563c8448092b3197a449c64a8d5b122624342b8866719f64214b0e90892c963c647d88d2f263e4b945d091491cd25aac340868718864614aa5926b10b65e5448f910118ca22ccb12963320c93ec6bec870f122613f471987ed0f763c84bcd953311f24964a0292ad282e240448390852c3a592c6168b5f24b62a247c5925324aa2db49308b0f2f222da45c2911b24ca1f2c3e1912b197a449c64a8d5b0cce2434697931f174245247d88c432d561a04343967724d6552c8168c35206e56f4b578c7f2a0557de73d95f6ac3b240c480870f256613f43338e330722243c7f3910b03f2587475e92f12c6a4c7c8a490f9285a5e6470192c4ac3b3c641c889031fce50fc885890f0f96240438787ed09fa24342b886671c6658d4b0e93b110b650a48a490f90d021a1cbcc91012ed55876486961d21855f66489890d120215c4bec870f2a1e48cc17b8303060a3edc4878f191202243445695890cce12bc86f90f30ae25cdc48184e51c6653bcbcd938d121a22b4ac4890708260afc0a0930929fa3bb4b2582b7273e41f29c6d38d2762216cb5894b9027a5bbc8a4550f9202199c48684af21be244c209857107223c64bc4950f121a244c20989010cce12bc86f90f3115a15c4b9b89032b9e3f42a87c90f2a1e1aac09893ff2ba54e36272890d115a15c4848938d0d5658ec22b95d2afb3244c20989010cce38ccbcd88f90e1e5f6448382bf02824464beb8903260248cc181830521424c247e3817709fa592c15b939f1e3241f2980c91311f21c3cbec89072f364c0448092b3223224340a082bf082622b42b886671c660e4478c97892a1e)) (q (ReplayFast.packedGroup 6 0x240c83981bb0e1e575471996a31f423c64ad79341120216ec481870f11f606ec2e185c520e6171c01c87c9026243cc177839108260b6482c95fd2dea5424ba68efb264e597c82455d58f6e1efcaa1949b245a458477d95d4a6831f2427e89010b861714839870f268156be33389009f4338cc7d08e33120256bcaa1910e9f43444c47c55af87225a8cad7890706ee0bbc7d092b3075a464a959d2b319fa4f2465e8fa1028204ec8938c951f4631fc8308a9f1f02494c92a8131161e5e445b78e3322262a2447d93cd27f22dac5c2911b24ae498409e8ba12d56498cad78c2d2a96241c8959269208249c4a7f979b2d460ddc884826f04d23c6448086672ebe43e4177953b1f3a382cace8f97299a384c62196771ab6313cb888d2f27c556be7d08141027638cc480910f0a063c64333975f21f23e8c098871d2792418447d80392d460bbc1c887c929c248b43df90730aca56bc1d695091efd56be4808e33221e140c3e48fa10e3a4f241c890611e32199cbaf90f911f600e40a0813b29c248b43df90730aca3e8c09892b32d460bbcbcd95af1efe4ec48df8e271c3a45eaad7c9011c66443c28187c91f421c749e4839120c23c64333975f21f223ec01c81410276538491687bf20e615947d1813125665a8c177979b2b5e3ecc7bf93b11bf956be4808e33221e140c3e48fa10e3a4f241c890611e32199cbaf90f911f600e40a0813b29c248b43df90730aca4a5c7d18131027a5a8c17794fb1fe656bc4c4885d0dd25424372922b2ce6240a7bfcf7f230a1b9cae84fa19202199cb5182ef1c660e447d0890706ee3c64787927d23253c3e7d089072f365a8c1bb910904d609a41c882ef1e324cb4480866720c223ec01c92b32ebe43e4787826b04de09a41bb88fb00720bbc1c882db04a647947cb8e0b2a76583c0af91bd23553c3e7a680dd1f6654ecb078411232546f66fb8df32379382e47d8fb31de2019ca7d4fa1920238cc7d09543221d3e867d089011c664a5c333906111f600e495996a305de5e6c1c881311e325d7c9a696d321f23fcc06e80df1c1652248bc8e19287e3ecc7808f0f07ae583c9ce8e391c6e46f46f9941c9c17037c06e8ff31e3204c494b866705de45e470c943f1f663c047878f19026204f41778e0b246e5c0a787cf0f082243d4a848fcb2f66577a7d0d6a305de4f24916906111f61c3c98f8e331202199c3e48fa10a061efc36f92f122de43e48398565243e0b6c16a929700725e6c1c88e812d460bbc9e4922d20c223ec387931f1c66240433387c91f42140c3df86df25e245bc8398565243e3abc1c88131252e5e6c7f995af10ba48ac481806d1f2e36ac99d890f0ec21da445f91009d03412c74080dd21620f5cb07916d273a3c247f5919324560e941d792b5239a3b747d94e81ad460bbc98f8e331202199c8b790f9072204c483088fb00724accbcd904b01ba382c7d98e810cce0bbc9d88369273a51641ab97da9d0346fc8c9835306ae103cbe655af8e1e3dfca2c87691fba240ca1f8fe69c170bbc6fe866705de4ec41b4939d28b20d64bed4dfd9bfa476abedd7db12055c0e8ed91b906b24e7270cce19291152167ea9594a793418447d8e3308265a8c78c808d05b2240433396d301c20bbc098803907225d7cae7910f20b243e49e487af0f661e7448396472a123fcc99394852e054d369a68e0aae074124b81974d131e1ab4ad78902a0c313f4719910f12015b4e47d8039207a5b4c7a65069a0d2386670c91789dbb5be47cb52b39e324acc20a89011c665dd447c8667115a15c4b51979b02620da476e880b102246143879235222a4184b518edd10222404456979b1c66199c95984152eee0504bba88f923da140ca4992e502764e6487c870f06d215c4098880b230a48d488a8e81121e39ec47d927d243e521473197031de6240c7d1953d1e063f8c7cb5061920e470c1648f7f20c156269098ec326653b769598369026238cc4808667082a5ddc47d80392eea23e49cc90f923da49f420885712d460bbcbcd8edd120e4cb4884826b2b125a24481959d1f3a042ca0e8df902be3804b078326ab131c3c48388ad0ae2199c73d9185231248d488a91c30592562435586b1293654d474f8fab1de55626456882b1d0241843b894f09dbb04c44808667115a15c4b5182ef07221acc431882b1cf63b72959d6a305de04c495988fb1202199c2b883912f1238cc09e910f2926140cac492e523260c34885945912055626ac483912d460bbcbc489010ae2199c0988e7b115a1acc76e882aab13241c1c896a305de0ddc8c94edd9d2e4b5476e52b39202199c719813d2eed5dce3369772a22713c49695133a87e45e2708d17929c23844a5754e1a2c245e46ea8e111f2d5a8e48689012d46244c2e38e33221e3f94400880329355f664318906ad473c64480890d1c665a8c2e397d905ee538448757d99202243433396a328a212bc47c85710b8e487c45694c32fb238ccbcd839122664ec443197892212241c98f83c324fa4e640a0813b04d2524c87c8719255e51fc2fc89031fc656747768f9d2226380ca17513392025a8c2e3913325655a8e5af97d9153e3e04929925516da496c4868901115a15c43338cfb2f365a8c91982f70606243c84495892bee4ec46978131028204f47cb8b0f17425e445b4921521e616ecac688fb1206) (q (ReplayFast.packedGroup 6 0xe447fd85050a06171c48792970cce5e6cb9287e70fd64cbc7a2921f246e39f4b69937301b2549c8518f2d075646e2b08d6112a923cb46ee81bb2a56240a73ec7eb0b3239f29e5c913279624047d08227043a241c11487c9213638cc38787b72a865f74a63922d24424c6448185bb11f600e4487929707221f9c3f5932f1e8a51a432595bb207a3fcc7dc9526a8d324047d08227043a241c11487c9213638cc38797dd298e48b4910931912064a5c3f387eb28d216ec33389070ae222b43598863264a5ce4865978723b951a667e8c2b22522dd4a348a891f16494c92a88fb279a2a7c87297c516de2e0c5cc8b5f16d25334ae3954b24ae497c9328c43189e499c8938c95121e4f2c80c8d5b1a1e32f45d09677164a4facb0c96252e2249c4b9d94ff2a2a49fc6508cb52a3652a468b8d2727ba34bc8734fb99f723cb27a2d34b0e023d12997c5bb0cce241c3e491dd0d4e1ab4a4d85652e72487c230934b10ba4cba9e5c9011f42089c10e890704521f2484d8e330e1e1edcaa197dd298e48b49109319120616ec47d8039121e199c1c8890d0ae222b43598863264a45ac9e591dd2e5a12b47798f011d42549cb7d8eacadd313f4b744ecf920e218ca904ffb921e48b427e88fb0072141428189070f9224347fd88970d66218c9579325293651f4a6291dd28da3b3c779943f1dfe466c9d0810d27ae46c2a93c0d91f664e840fc919aa63323ec01c81bb2632591ab51c3f51fe13e867198fa112262404b5192330e26549ab51cfa11226240471996a30e265de2b51cfa1122624042e38e332d46443a6eec8fb121e37747a680db1f66428c9a0c1f923695a8eb5184f111f15a8eaa1890f12023e8448996a31c660e449a0890302261c4ca96936124523cb48d981fb09fa23ec01c8fb3209e01b47cb53419f42244c480889b1c664d04a95531980da3e5aae1d0732b854d067d0871312253e86b518e332f360bbc7d090f3268223e498c88fb007224042dd85c3095e240c0dd9317263223ec7d089010b76240c0dd8039268223e416c84f12dea3becae984570f9a561298bc7cd09e25f7498b913f120e48d473c845706ee445cae98f11200a09c477d87bb1d763e5c916909500da587cbcc91631f3a243ca6b8f012db254ea98cd34111f238cca99934111f2139448093192d464b7c4834e1991f63d3470c8fb2a74309e49d053419f4243ccb5182ef1c665e6c9a0890706ee44241378269280a5ec447d89010b76171c2e189031ab606ec934954329363754ace8efb075a0ea47788f9702163ed26ead7b111f63e8448085bb120606ec2e18667007204ec0a094051f464d04483979b2d460ddc884826904de3c64098813d21e60bbc71983912a86526cace8efb1de23e5ca9d810b1baa15c435590e32c8e0edc91697891f7949a609d8141224e32547d18c7f185a04f45d08131161e50e492a9257153e3e04bc88b6f24c23e24483912b284e5aacaa59269208249c447d890303765ae45bb93cd0072573c65e83911886313c6329629194232d4a8d8f1b16be2da45bf8b952cee30d4b578c89193a32c4a1a8f7d1c2248b47cf8a891a5e4fe49588f8f2229384647d813b1c21445695195f32d664a7abd8c13b028250148938fa318fe3254ae78cbd0e3a4d04483979b2d460ddc884912b185a04c4587943924aa495c09e8ba11e323e841778e33072213f4bd887ed15121eec7c587c30f964454bc8923516de49847c489010cce5dec2dd91491ab6240c5bb9427164a1a0434396b92d56310c69791932496552c9358c4f0822103c8208c6524e258a46508cb52a363c6c5af8b6916fe2e54b3b8c352d5e322464e96cd19624fcca1a8f0b1efa247c83c93df299634048c2885b19f950169a089072f365a8c1bb9109225630b40988b0f2872495492b813d17423c647d08e33280a4d04483912b185a04f45d0979b2d460ddc8848fa11c663c6448085bb12065ae40988b0f2872495492b8b7724be3e2427e97952682241c96f96a2af2b310c9358cbd0cce4524592977b1ab609ac99690f305de0e44893870f0fda54cc3dd8d2f23262a2488a8411081e3e2c91a979124962dbca1396ab2a965e54632962516be2da45bf8b952cee30d4b57951524e64dec1ee960f18fe32246518cb52a363c6c64a96cca6f7241c6168f8b2f222da45bf8b952cee30d4b57924b1886356c7f88c951f960fb41fa8ca126f64bf44878cb51c46546c8338f1b1f1e57ccb598c8b193a32c4a1a8f7d25624a8c94f924520fe2a742959046a80b23ec54f93cd1f025e445b792611f1224042dd85c70b8a240c5bb94271ab65ae4b558c952a96449c387926916be2da45bf8b952cee30d4ade962524e2501485883dd18fe58a46508cb51eee104c82c4f77997a546c78d96af1912327465894351efa34bc95893df2546340494f8cfd2d6657cc7c793f915123ddc40c93b4a80b24042dd89030b8e23ec01c890706ee442499690f305de3fc48af83f307da103c9f99447280a094c8f28f971d663822a02c5bb120623ec0dd8039072245e4b23970102fe057c8d556cd993a32c4a1a8f7d25624f7c9518d01253e33f4b59941f2be6059cb6653419f4238cc1c887c926821c74ae7940511f600e448085bb0b861714481907303761edc3df9543245a53829a0c7c91f4238cc9a088fb007224042dd85c30b8a) (ReplayFast.packedGroup 6 0x3eb430286af120620ac86281952c0a4caaa17c901285e51c2a36d46d287e1b7c77d88f91c1e243c8418f29238a527c4844e0f8d52395ca2d5605a45a24248a18391007238626fdc7211ff623f41e18415120a53646fd887510fe3884b02890511fe523c707942e9c433fac9c5916cac0b0f0c6f988f91bf63eb443f887505923fec47e83c107621054482841112f65364480866721965814311948712063f040ca819903223884a619465054a549c77d91e525e2386c85491ecaa4f23e416494af1dda549c6e59516a8cb23e40ee81e3295e3bc47d99464aa4f3f0447c82c9295e3bb4a8b802501be3ecc85381e3049d37ee1d88dcd2bea1c8420a890529b22404a38c5c728e1388647c82c9240e077471050a9a8de3bc26f9c415120a37cc2e389009be710547fd88fd120a536478c97729b9b3fec47e8415120a536448085c71b9a23e478c97729b9b536420a8ffb11fa241448085c71b9a3c64bb94dcd9b9a37cca6c897b07720ec41e08ffb11fa42a44808415120a171c6fd95272fb23bc47d99319290e52bc333906f28ca3efc714506f882a2e847fd8b0f287249545af8b6d11fa53644bd841307860ee41d883c10e424c648548dfb20de2a7c7c0979127e25aac9e68a8927f25cd4b3b954d1b9a37cc48089050b8e549cbec8ef11dfa3ecc9c99487295e3d5c87481a924ae49849319493190232f42078411120e30ac61a95bd18a258a4933904111fe2c9471480311dee55e402f8fad1fe601b464a959712062dd4b888ca1121a33f4894970924ee3d2c64494ff253e4a8465b8cb32a3650d4a548d011a324e5c94291c91b8a371c62b8e4d2dfa47d416290c718863c949538d2321e24154809968d1a5e3daa8e4c8ff006252bc48088fd120a4724aa096fd058a392c72481af1c0a5984a0e943b1e2654d48394e4d920623fc7258e4d1c9206bcb30941d245a3c4cac44e299f2e23fabecd7d92916386c71491b528aa46fc1b397849c4342348ea92071dda38847788dbf2a8158f612991a89b9b4c646fd8415120a24042e394d911fe37341e183c12c79373688988f8a9bf241427891450946537ab1ec8ff2c7a37bca57563da68a3e5aaaac1bb2b395f6698281e303ce5f64aaa552791fe0e44484506f920a240478c977a9bf73fec47e8415120a240447d94d91e325dea6f9cffb11fa105448289010cce171c1dc83c329b237cc6fd906f082a3fec47e8901121223fc6fc8df3120a199c2e39527007246ac78c90f92ebd41be47d84fd25f241bcb1e5595921a07a4a9d5527872223fa9d5cefd20d5518e3db85032936518cab9551f9be637e4a0e50a99ff623f420a890511fe3e8448453199ff623f498c90a907821054482897b1212547ca928900ae4b438448050a983c242a48485319a6325c940f0890d11322402b92d31910f63bec7fd88fd082a2414a6c972512f636bc6d8890922860f049d5890f26764c6443d88751df61c847fd88fd07620ee41e184150826536478c90f9120a5dcc47c948b2a4e2414bb988f911fe0e4487c82c9120e569c47d80392f3647b493e949b234e56547898903233a5074ace8dccaa4f2414bb988f9291623fc1c88de7271647b4bbb8901293623eca9a944d00723c4c481919d1b9a5072b92d2f90a064bc48b78667120137368628dfb1b9a51ac3b0579b8cce240298ccffb11fa424439083c1082a2414a6c9319112222dc487951d1211547e6d88daf22864eaca8f53198b8e2402848d30503c2077484897d9afb22432b08c1e123b55e16bc2948b1c4a386c8bd545b8e42516a7fdc13111fd441648795df287e44149ea534580ce4d12acbc899255e2242870c5c70cce43827d6cfad2af142ae6f390aaa8ab2264a2a54e79d4a063ca7354b5921252d4acb54558e4251529b1c9030d064d8a898c13111fd585684d821f2c294a966868d031a264a9469491309d4f3a5c7538ef2ad475a8c48954a5921652948eb5101921637b4a528e7caf8b494c47f8b25165a5f129f8cb69284e2e149ba4ddb9bb637848eb541191f212bc3e68fd29cfb37b46f291d6a43f058c47f4f45aa8a43cc0cd91eca65f3bbc9e292eead9f3e8409888fca4733e2c9298b2d2d4a2dac91c96cf12014a5e69393dda1ce4f729e5c2bd1e4545662e29158ad8f48f4b63543796ee50dab01d6031a3d5b0647d806d2d81449647d8a9f279a491a9eed25127ba493c46c8f90aa7f12f48ac4ff59212466c4b88ff4a5d7242c38d92eaa7b70b0c9ed5393966e2ce447f93932a7d527e47c88fb295e4724aa294130e4250eaa09c8fb00725b4c82294129fcb244c45b95b8a2bb48b489b4e359c6a241a9b5c90503664dac8ae566d9a1e59b44874fa19f42087448389011c6648cc7f282ef05ee243ca4f890c9c673e84114821d120e2404bee8e330e1e3834a6388fb245a00e48928fa1045208744838e330e1e383447d80390f92426c3db9543298e1fac3f3922d2796240494b97dd0cce16ec461932f1e8a487c2b585651cfa526c9a696d30d4e1b0c7f980e128221d94766885d0b364fc48805125920606ecb239125227a450a9f8c67f1e094f2e7d08229043a241c48097dd213638cc1c8890f27964fc438c85c71136550c27e94c711f648b47fd80392c223e84113821d120e08a4719909b27964fc4aa189012fba1c64a63922d09fa4c6448188fb0072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5247d18905122619b427888d729da4b4c87990b8a20b15c444c918eabd7241c1bb95eaa853464ca148fff91b22412a62d4c51ffe460a957c1f92b214b76481934b0b764b72712cca324ee53fc93f92872026493c87390e19a4e345ca54951b27b75b9c65b55e1abc224029d7c867275d47c685888992c45488e9118fc323e23fac9ed9206a9bf1df43c2891ea8e71aa4a3953419f663ca49a04ffb9ff623f420a94d9120a537c47d89011e325dea973c909071607ec8bc52a7a24e3202a6fd4df11fd38ce91c9676a9bf3fec47e8415120a25eca6f890b1c662422952d68d254a4a9c9738f6aa9bf3fec47e83c107621054482897b29be241c87088791106389428284f10a0623e495782c9220a24340f492071c662422712d4df120e438444188791ff623f41e083b1082a24144bd8e25059244148ea948729be241c71282c902823fec47e83c107621054482897b25fe3bdc77681dd240e38cc48452ffa5fe521ca6f89071c4a0b2487083c107620ee4209897b29b23eb48cc94df120e43844418ffb11fa1054a6c9493120146667ea92af121e2434aca81e906ee466490395cb2c2a009caa051d5a3aa38cc48451059fd64e2c710923728a257d297fd4df120e389416490e111063fec47e83c107621054a6c92ff220a3fec47e8415120a25ec7198908a20b379c0f4890d255e524c48052ff9c4a018ca6f8907059205047fd88fd082a24144bd92ff1c66242297fcef721c221f41e083b107720f0c4bd8de7294a44040f481dd1bc20abc97f890d1dda13143fc910512113896a6c94df120e43844418415120a444c47c5199920e0ddca3a91991e7e1fe471297b89f5b536420a90e11106444c48254df8e423fec47e841508265364a6f8ef71f5a4514a6c8fad082a2414a6f83c100be423448185d1221e24028a2c8f9228a448a7d6c901082a2414a6f83c1082613c447c805f211a240c2e883c32a8e3d047f98fad268a13f42828ef70e423fec47e83b10772103c208897b29b2199c7ec959728da536420a89050a0a0f0ca6f84f111f23eb41e0805f211a240c2e887211dee565c48695471e823fcc9a284fd1ff623f41dc840f082225ec91b8dcd10f23f54487838d2106037c06180c1018a5f246ee8908a10748dc48185d10cce420c865546da8da141448185d12b2e24347f98fd5241a48b43b095b7287e5684909520d8a0a3f54487838d12061744acb890d1fe613c447c84fd2a8e483448780df0182036cbe49430a41b420c906921321f23c4c7a691b300625ee2a36d46d291e54942b285e3112641cc777920d2426191433f8f13294248b43c58fcd1e1224241c8941328c60374982978aa9433f7c3b0943f2941420e2828fd50ba2565c486866709fa551cadb922d12123c64a0955b7921e1d84761943f266656dc84154dfa90e3fec47e8415120a25eca1787211ff623f420a890508265364a6f94d912f6104c20a8411081e0ec41e08ffb0e425f4c6fd8df310f2220ca5a890511fa38849a891d6a9bf23e47f694df120139060f08ddaa3af24341b4836d1f2e3c640f091d7240e46fc7178e411212522401c8e372cc25e6c93e54b5920a200c40087f92936243c1c6836d1f2e24240fd94b49bf748dc1d8897b1bf65842bdcc90f1de2428cbdc4dfb9ff623f42b88900afa73fec47e8415120a25ecbe9942f121637ec4bd8413082a24147fd88fd0e4248b4a1797d329b244dc28185050782200c7ea890d121e46dc0a08eec9bf751b42b38dfaa36f242c0f0951d121150be7198908afa7105448284130e425364916913729363bec7cb5497a92e412a6fdd46d246e0ec44bd9610a1c351b491b8ffb11fa0ec4afa8571120151b67fd88fd1e3210544828ffb11fa37cc47d94d92ef624026f9c8ff1be623e4a368415120a3fec47e89011fd6438402f8dcd076225ecb08578ba372522c9038e412f1551b61b4841328da551ca6c84151ff623f43908dfb120e241448085c726a20ec46e68df311f25f4ca17890d11fe25ec8ed91b703ce0784b4e92ad12120e4401c94950b22469c9cc8f1321f246ac7cb8e0125b1525647f89091bf6241c1e083b12d3a5254a3687970f1610544828ffb11fa37346f988f92fa650bc486897b23b607840f393050a06551ca6c89010b8e524c39083b929364814a1f945b1e5a0e4420a89050b8e1c841e083b9078625ec7f392170276240c78981411dda55e47d693451fe6484c3b38ef10c3a4eaa96cd2d91c155a7620a890507623fec47e8dcd1be623e4be9942f121a25ec8ed81e1260a46dc209946d0a06551ca6c87211bf6241c48085c726a223fc1e0840f082224241c880392d3a16448d393991e2643e48d5836d1f2e380484696f72b26240ab4ec9090a06551c483949b20e64814b4e91dd287e3fd4a728f370d86243aa36d4d91202105448285c7221e23fabc5c2c51239584648683692c223e5aac9c415120a17443908ffb11fa0ee44bd922d2d3a1b7c839890925e2469cac993990c0a180cbc5542f9ff623f478c942ea6a3241427e91370a624be2a17c415120a50bc2e38900a85f10549cc90f9120a53648f6927d2eee37ec4838ffb11fe37cc39083b90786103c208897b290e50bc87c850311fa218c8c2845b11f244bc8c48e7b11fe4d4447f946d1bfe37d47a1941ca6a34d4474f89012aa22264a388ef32196) (ReplayFast.packedGroup 6 0x4e14b409392a5b3059448e5399894647ca9d3d607274d525647e8591289d54be7ea952ea637128c98d523f88c64612921d3f916be3e3c7c597912e6a2404921923f2c8250947819392ad3b23fc0988f1911f946de431916aabc3240433395e0acdb546ca1a8f1b2cd93ca679483470696511a9a7d637269d444e09e9113120958462b895409c631cb4397890525e238c2bcdcfe5121d4b46968890ea26b2434a25890706ee00940319134ad3f3d8cb4f4dc9ac82372271bd4dd11f94a5e68b9281252d465e0f19196a8132c9479397c516de582ca138b6b28125a7aa44c14111fd475e64496c92d4152d620a94d9120a13f497c4df3a78a41cc3dc4dfb9a1a0cbc68757d3827a2442767c45b1d9d5df648883772ef93726894942512063bf4af18ef0a5df393c83992ee9c0338046e457d18b765f42bc5c90521e65954bbb4f1da70a3c749c94df79bee46aaa31c17123d724045af91eaa94343cc2e38fceaa4b451c77e8f2ea91f552445d9038a8635304a7c52139faa3f92ad0c91321ee40d2a95d0b107ba54aa96dd54925b556de1c3838f1239483648084a9284537761828fc6aa43241c3e49520af9309f420991f0a10724441149376a2e3244c1ee82eb2d4549e67d0813111f952b615d94aca1c33224651927729fe49fc8709278a26b44d4a3a552f916e54bc4d491709faf0b247eb4dcdad423224712546da86a5c56b8a8cb2a24708a471d52ef8b264bbab8ec9132e3a42d28a2c09d0142481a7e0cfc12085550647e92f1230958564888f4523333e8447e4e3b84fa4f2ab03cfc32c0e57c6af88906aea305d40bb9142a82347b447f8f19026623f2aa4d549118a243a8eac4630cda145a749ce9d1d264542afcc907043a57e26f4cffb21253c9e7938b3724aa50e45888b0f12be2ce26f1c913120a235c20f578f921e240c46383fe9ebb23e48978f5ca65f41cc99756c7ad8e24029c8c21b272148e67cb88feae030954b80523f9ef648fa9d3d3a711f13dee7bd9238a90b3944a424e339ef638cab67d6cf12214c9e99388fcaf075e0c4884e559caa5e3aa28c91304fa104c90d538ba7165142aaad55511f54d860988910a9f31feca394fad827a244279dcf3b12215deebbd8904a65b08749964f739ee623faa63c229298d5dcebb989049e633cc447d5775aeea24127a2c13112215cceb998912adc35b844855601ac022442b09d613121540e648990392435452e8a58904a2ef0a0c8bb534581124d12899d22d226545468a888faa9db53b4482527d91b249f2bbbd77712093cbe7978ca8aa5f54bc4894db79b6e36cc9c955459b7a36e49c950e3a1f21a0c87152cb8e5e4ca2b16c90d19fa58b2a2bc1bb28ae4b2aae8d5d1121554fe24f953eac6f24444ac9192a19b43cc858887b22bd3f2e7e590cca20b0ddc79f51639eda32c4659912719024a7abcbd7971209579e7809146a4634b548c850b9916e1daa94ac90523634bc4bcb51b5921e46d44a991b0a44f489c94a8f5ea39b39846f551a19bda37848d05101a60a481a797ccab28063cba6f5c8fb215a3bcc25f91529f6f04c447e551391fa19b4a899184aadf242411483912add513e47e856527f9472e48582bd00be481aabec1db2af957960ab81671e794ade77892b702d23cf2babc1dd2a39467e0d780e3233d4abe957890ea29745244d3914a9c5b25548d552ffa5fe2cdc4888b39243e050409e814d0296241471692332eae243caf2806700d6428448189130ba23f92af2c911026223f459b8b39243e4bfc0a6814b0292050409d8e2d2eae243c919813d120a3c64ada93851dfe3bccaf28911026223f459b8b39243e4bfc0a6814b027604f478c8dbb239623e47d9904b289e52bc77d8e311201579648990431f464284af2890d00ba24042b886671f6e37ac02e890f24660e9c7e583bb220252948e690b9055e16ec91886c12a16180caef4deb9bd642c41d995e721c6473475f85bb2462432c2fc85f523fd37ae85a94a51bae37ac8254e31920a235c2e394932f2d5d5e09d8dbb05ee0be44898f9700ce472cbab88f8a39704f448288d709e24b4c2e389009c5b244409e8905028204ec59b81490296053409888fd2b6a4e1497f8b3902ce487c9638235047208f41be8377121a38b41be823b047208d477f8ef3239637ac6f082ab1c62458c16d8908a3970ddc486884911fa4ebc09e89050276050478c8dbb23962434424813d120a04ec0a088fd1e323bfc33691051f4624042b88f3927fe501cb1b890d21623ea476587fb2ba558de6f396232c6e240a882c90d12261fe48828900a39723e47d9806323964714aa2944f1e8a0ddc4868fa3054a474448090b10d623eb27a2c91311ae1fe4a768f4529f24d82716c90f1c5a37ac6f082ab1c62458c16d89089c5b38b4033806b1f2e240ca0a8fa31b562422716c13d120a05240a5814d028236ec0b3921f1c5a378c7d98de901ca23e4278866d23aa4744a0889009c5b458c716890905b6094c9ea97511c7646c2a0ac91311ae1c84a9589c328293eb62b895aca5ff2cdc59c921f1f3a2422a43c13b1221410e488837705de4b1aaa8c9010b8e24042b886672aa1548ea918eeca2ef017c846536192264d8444b871322ed4d8648991d123b21cac8589177a2ee240c8719361208545de48988b922ed51467f59450a3ab3c6409d813d0296)) (q (ReplayFast.packedGroup 6 0x48dc7788fb328fe23ec77d86c30eca3fcc83180371bde3bb2a3fd49b290a51fa85cc909120e4c14488821d06ee4424134826f2d3a1c84282850311ae45cc45b90b9226a171c48050b9916e1c849e189070a0614147ea88d7260a0bbc85c8fdd0d86526c808945322ea20747b48f1f2a761af491b8ef12522521477f8f66a8ff23fcaaa8902a74b171c4805135920e0ddc7ea930505de514c8ba8737103a242c164890b120e54ecaf79135274a4762a1bc13123314db69b681312332242a862c90d120e242c0f4827d2155525e7a6922d292d45d68589175218a242abb2d765286d5b0647d80392d8145ce8b9890b0e26235c45b8ef70a0a3f54a3f8900a2e73bdc45b954322e639bc7ea84fd0f4223ec8bb89032ac6431c48455639e823fccab1949b2a6a24028b9c91100be36a46d68fa322e63bdc6d78c95116e550c46b84fd0a0a581439088fb1faa494c8bb925512062dd4be2925728f62dbc858926117064dd47eb922d0f4e32f44848c4328b6526c3619007260a1d24a458c81240e0b3471782c9120e30aca339265121a33f44808893112a47acae39651208237a41df90f71ba65bac5d093eb186a58a46258ca124ee53fc96e84c10eba32ac65a951b2952540447f52dda45a23ec390876525ba23fc1568f092b6d37a644a889305de42c43a48da91b5a3e8c982948b00be481c71782cd121248b447d9177120617443908f41268a37a47f98e3d1e2e1d9496e88ff20d60aa4784839100723bf4b308ef1037e547c7a68df7210d540667e890d09fa23ec9e684f115122a7c69789112a8654049b980d92cce5b2494096a11912327465894351a02346495292a3253e4a7494c971127f204c45874df79c0237daa2dcef70a0a3f5427e88fb22ee54d44804fd79dee14147ea84fd11f645dc7eb86c3293654d44804fd79dee14147ea872109fa23ec8bb890328f642c402f8da91b5a3e8c85c873f120254d47eb87211dee516c98291cb28ba3b4aa9ac9031222513447e813111fd45ce7fd89109faf3f5c48352dd92061fac3f38fcd0cfe4b726fbc0c3018237dc7d9511fa6a640bc88f90daa54b243467e8d01272e439c82a92a5202556dea8080dd288e56dc8b95561a5425582782c6751e094d9e47f816926cd50ee09e88fe9cab23fc1cb8113037600e4716536791fe06ec9b350079cae401c72a4e05a25e00a48c24de59bca244a8b7d16f1332453ab8acc8125425c52b2bc8f908c63a52a4ecd1f1a42215ca4e8f1d11fa3cb69c088fea1e343c44824e49a8562442725d5171ff60bdc1ea562bac56310c94c4f23857e3c8a87ac2db072a43d2792cefb2f05431e86389111e4a24147258911026223fa725c8fd1f4223fa878cfa111fd431e4888f25120a235c86388f907860f1c1df83c5076a43cc84d890121e2551c73784fd0f56140c725890f26ee0e2c6f888fd269e199c47f916f283643e4724890f11f6242c84d8f2d2a7a3bb4bc28dd32cad392648688992b2e15c42fc90ca9c973c9448290f10a061eac737891111ae0f0c879909b11723f54acb890d11fe410c098890711fa513483950f19e4a241446b90f32dfa23fa792d31f11fd431e47f90c721e6235c27896fd1201431e98f8904a3eb2414278866923d95bf68878910ab23243c0fd95909c9b343c6509277196e53fca8d9335295250d499b8cb12706451ab2ac8fd246e59549044dc7a162373c480971d91325c726e0c131122137166e28dc12839472667d8d0127b22364b1750a591f212a47f654f7920a13c4a7b52cd91f213c496653b9a7724292942d177214156f67d094871f46242a874c8fd1ca6393c431845b2a8157a648681e906ee0ba46fe8fe91f3a57a29f5cc4327d543264808677219154b648987132a5938a6488821d26ed379617b8f36aca3310c484926724d65944aa553ebaa9a313c9f55297a9524a5a8d1c2bb2e7937b66f38ded074a468a6f6cded1bca47427dfd3f12d5541be9d78f50a6330c4c18c9648afb3104ca6c87baaa2f42d44bd8ff09d233a447b34fcfa57a3f3a6e5c385071224729aac90d2aa658dc9aa9586aae71b0cab955e7abce3cba854c8fd08ae507a9d5d3ab1951386e48781f9067e46d2933d2671886313a9b6d36d1c75549e5af93f0a8cb00e41c89178a98723f447f81311221527e7c5924aad4f13c4b534e0f921a1abc4249182add743dcb7592bd23d54cae59696a4a8c75aacae394631741460e8c1890cac0b3e047c58a9f09ce2a22862c8b70e262242815c8f9215a40aaac3d5871219441688289069d3f2e0c5cc4f43922605c479b4df5985a08f46154f1dab6a3c72bd1c66d1202574c2b884a322d955463fc89012aa22264bd14e9d9d3a1d8ab7bcc432a9a313c93393eb208258a4650927729fe49fc65a951b2952345c69390e720aa3e44b468f6b1a46344c680943519625bdc64e523fa47e23f2906c66924195ea639197a89e6f244c1fa9038ae275c4c48954e583b65be2b95c5772e553cf6ae9931aa8633bbc8399430aadb1abc77955e5abca55b448e816b1e794a3e9478f60a32f09a48cb5183a306267c8c856f7986a5bda7fac7b9137e1edaac9c5710b514b468508fe5a466244c7f288d70e424b42b63cb5f2d8d3d969d8930b1eca241ab7bd6af19114eaea6f8caaa42f578c88f94249fcf23f4978920590c615c49fe5681a6a6) (ReplayFast.packedGroup 6 0x3224b3c91c8a34f116cb08557590c6116caba9610ac0b24441c58908a88b57bc6fe94449f7f2dfcbb8579191fe24447a28b0f2f223e0454f8fbf2c0a24448d38913121223647a288fd161e5e447c08a9d028256f410e96151216401c6169043121a218c2b886671e7645dc77690a123e2564478c95870dde46127dfd08512053e067c09627164a5c6abc8cf45161e50e4bc88ba12d8e2d7c92d4f2da23a5a4c7968b0ea4b7496c7df4e139f2a5b1c93092171c25499e7ca96c724c2509c7095355a6aa24429a0d341121d4396a3890e4ac53319cb14562598ce5892aa6d54d24cd5716aa68c50a0cf552c933574baa963142ae3cb972b8d59de5cb96769e4f3c9c5b657359e4e2dba92bcf2724ad495692a8b6cad8f49545b74f95a4aa495a9fcd3f91f293e3e9fc8f8ea23b4fe45b54f8b9f164472929cf8b24a53e067c0911ca5ff4bfc47d55e9843a57a27bdcf7b2d8d5d7e0a1975ea86f04f44884fcf9f9e244aa97d52f12255e8e72797a2a427484c48957d1afa224127e0cfc112215206a408904acab0404b2a4f2384363c8a925c13112215a9eb538904a893512448354a79152529abc5c1712f154bbe72892eea2e704c447f53b9a77223e2a8bd51712255cae3fe972aaf531fb4bd4532da65a241abc8c8ff027a2442b02d6051e8a23fab02d60515123e2c9299255161e5e448b9924b11f62a7c9e693f9286e5cd4ba555b18de61bc48c2524bac0a2a247c5925324aa2c3cbc88b6f22e623f4592924b2b6223f433389112d3a5ba2ad8c90316ee509cba595b120ce59045ca8b7f16be2da2b02d6052b8a2442706d4c11c19571609e88feaf0b1b7ca7cc71f29f158162788ba1200e30b4b029785153e3e04929925516de45ccae296ab16be4fc2bc2cba12daa5e145928f26af0b45ccbc25605ac0a3e3433497c51f022a74a4295c30b8638042e1863f0a5e4bdca604e01a292164ca6055c38cd247b4a40859129815216be28f81153a19a4a4285c50b861fb4ae15485a3de52142959328a90b19a48f691ef290a164429895c2ac0b2a7c7c097c4a34f401c61691a70b8e581470088d72d3e199cb0c8a892eea40cc278859128125f14a428f81153e14ac29893292b855026b028ba1164a3c9c8b98b6f2b8a5aac5af93f0ac33235c5d08b251e4e3e2cbe291732b8a5aaca1b961909fa5022a40c4ed29013806b0291a71c02235c3d78e30ac0b244409e88fea34f244447f813d120938c6718969eac2323f43339610a8132c9479397c522e62e84a048e129c03401c6168e01120a171c46b969f234e5f147c09605153e2a747189350a34f380448288d72d3e2e845928f2722e65714b5591a7286e3d8c9ba890511ae171c78c9774a6eb2a24b0c84fd2811586659288ff11f62a7c9e69618ac5b2e845928f2712062dd4b168f632b8a5f149ba4e01922204f447f569f964a3c9c7c6917317425714b5591a72d3e50da7dfd2611f7d5e16ae291a72d55384eb5595c49f7f3efcae25375a6ea5aaa8d3cb6f284d521654e8f812f8951c67c09252a86f2dbc5b5960aa00f401c5d08f89286e51c2792ca9f1f025f12a1bcb251e4d401e80388fea42f240c5ba91291d3d5906b208db72b6a485a803c13d12213c7e0f29108a8e3495c9308b5f16d945ce92b8b6f24c14dd65b78b8326e9520e47d8a9f279a4392b16cb751206495c92f926122522d845b6576591b2506cb724fb79f423eda6e5cdcb232548f691e9764a68733f493994ff268658b2a83c7d309e23fd284fd09f11f956fe47d82d92d815b2eb6595bf2a0d3f567ea84f111f154ee1bb953b29053f5646b8fd5121a45cca2a8900ae7f526c361973ea2e7171c4804fd589fa22dc46b85030a0a1c847ea917328e224028b9d173122224241778f1f2a86401c47f94371216140c2828fd51e4a174c39083dd072204c447e8f1911f600e445b9485122245cc47f813111fa3c942b28900a90b52148d389031e2606ecaaa91ab2e0e3e5c709933b2f0a525c7d98e011bf246e2b83d4371f2e07844854f259e4a526a803c5052136450c80397069e3f24448b988ff1e3e3bec7cb4f1f9212244447f8f1f2172140c2828fd511ae45cc45b9543293640448ba8131286e23f478c8ef9206215944804ef98e423fec48488fb1df24db4a29914307220bbc09888fd1e3254248c6813111fa1594480503192123be48a188ff072223ec01c9485234e240c78981bb2aaa4d9c7b98ef11f2e384cbc254538dce1bb47694f1f922224248b98f1f2286244409d88fe9e3f3c7ca2987a10f1648b485c85030a0a3f5498288fb12220bbc4848ffb22e623fc0988039072250dc81888fd12163c64a8483dd28ca3bec709949b2022522c9ac912ca8cb5e0c47f512d8f0e41ac84e846122593c7e916850511f624444849173116e550c78f91731df65e0c47f4f1fa936404477c91431e3e50fca3288fe9e3f1c843b28ff31212235c91688fb11fe04c401c814311fa3c7c9a65465a8ca242278fc6671201514e916891122e6514c77d8f9711fd514e48882ef12125a7410e85030a0a3f5439088d7260a23ec45b954329364044a299175103a3c7ca9d9237290a23fc4818039072206ec70c50b98a0614147ea872111ae4c1447d891105de24248b988b72a86241c1bb821d2d3a44241378269217248b49d2945322ea44d440e8f1f2a76))) (q (q (ReplayFast.packedGroup 6 0x23fcae78f971dee50ac97257a9af5243c46d8852912220e2c3fc89130ffa1fec9198e8d29b258dc9a788fd09864cba746d21b120a43c46d885290a5a149486c91371d1a4b9497793c511f95ea690d890521e236c4294852d0a4a244486c87f91226087448397a929b244dc74692e525de4f1447e57a99222087448382271b6243c429290d9106e20d43fe87f924665ea48c092e4a78b395426389029b6320dc41a88fb1b625ea49724db1921223ec90d88ff12221fe44898db129b243643fd87fd278a43c491989912b661b8479094e31216050c48293c51fe6131c48183f5022624048a5957521c556ce48993c5120a3fcc48889072b66242c72483f529b23bd448294bd257a2404a7388ff134e050c08990e32a9d392626389029b6336c43fe90d911f624244888e49243624143fd93c521e21fe49198dab1b5e50ac8c089069b6336c46d689111f2e23fa8c0cef51c9e244c26391811206242c95e8f36a857244410e8ef51222244cb1b88fd11fe56f4b9984c7120536ae4888e491dea486c48287f912261fec9198eed1b56393c4888909044e50aa6d5c90711fe2424ae7d615297a242aa15d637234e240290dd31511fd436648890d9045224228d3c8fd10c6469a86cc7f91226436448884132106242286cc8fd21e243647458ef712221fe4489921b04fa0a14485942b2bc2241290dd0f121b23a1474589110ff2244c2099233098a240c1fa921b2922241286cc9110ff2244c209923321b20e2c48450d9ac6e24443fc8913082648cc97290d911f6573c47e9789269e36ac48888ff262a241447e8fa1121136ae485890111fa24249e588f90ae24ffa98cd3052b0d573e48887f91226573c47f50d992221fe44898e4921b2573c47f50d991fa24443fc8913082643c4919934f2f12436448284c71206588c85889012f4623e447e857125ca3bd448887f91226104c87887fb2466131c3339611120643a489796231f9e47c498c95871b562422724c38b1211436698a88fe9b574c146d55491a432240485885712921408e811866d21b1486e48887f91226104c91983f502e2486c14282871c9143c648890f1226223f2878c901122244c4878931511fd43c6878883922a620d42b889031212581448887f912261fec919890526c6199c2dd88ff11f600e4877919d1f1a393c22a94932c225364aa950f1a1e2242c41c9153106a15c448189092c0a24443fc8913106e27049199451122204f447f5451920a482c9b186670b7623fc30e933311f600e4877919d2bbe41ac7648f8d1dea43a4a498fa3120e5364a1495ad2eae42c47cb8dc729493e364888837106a1ff497294c11dee1d8491692e71f2d4676488821d2286241c77b919ca1e3242448890f1027a23fa8a9d15311fe39a698a8904a2a7454c48887f912261ff43fd949b1cd253647c685ff11fe443c4804f8d8ff2244c73494d9122210543fd87fd2936454c7c692f90b7624027c6c8fd0ff2244c4888e69082a53643fd87fd2936454c4848839106a395448085bb23de18642f088fb297e1fb47c692e4a5d7199c78c94ec9cd31fec3fe949b22a61fe448983f5121258144889233120216ec73488fd0ae2199c975934f28a205dc0b890f1229e242c91c85fb05023ae2a28d2330ff2244c1fa8e6911fa40e4a284eb9a3e2432a975c8fd0cce15c448887f9122648cc10e9751120e40e4975919da1d24b92734cdc111fd5146485890912223e8447f51539222454ca28890512123edc47f4fe19fc223f2ad9c9111f6e23faa28d31511fd454e8a987f912262444485828305023e5c47f526fad8e509a8a9d2330ff224444858f43120a20d441b89131212454c93794509e87244c20a8f42a4df23fc08981fb0ec21fb447d94891f2e4af493754518ff61ff4a4d88ff0ff2244c488890b12022424b02923328a21fe448992330ff61ff4a4d915312160fd44888837106a56cc81c94d912120db473488fb0fda1d82a28d2e52ba63bdc887814102765364bb291432a4647c49829354a2a71ff48a995b32981454e3fe91530ff61ff43fc891312220fd4919890b207245c4a8b94511ab620dc41a919ca2a723ec8a994c0ab671fec3fc89131212242c919957591fe393c48897511dea4af40fd92c1120e05c448289012aea04c447e51c9a8e2495467d8c8116ee3e0488e8f8f284e2dfcb3b96ab2e8a30d4b8b8c4b19425a8493b8c8929fe4f6c64e951b29524724a1a97151962593c8a395b32be5454e3fc89131222242c48487fb0ffa0fd49199039082a2414a4d94d906da39a648088ff1caa044c887926f11fa269c7cb857103f64b048748906a9cf443c47f519d92221054482949b192a577ca60836d122223fc0898909233a00e4be3926f01924b9c7cb519d9222105448583d90822536420783f51a5e23fc0898b5f153a51c492a87ed120a2c9447f8ba119f632f44808c8116ee310c48483690262050c88788fd161e452c31b85711f025c6c87c86810d0e43a4a13926716d246746ef8c2d2d562dfca7390672bba4104b8b8ca124ee53fc7348cfb1902242c484878f255a4fbca2493932d2259dc9c48c8927b63274a8d94a9239250d46588ca92bce0a3479f4e698f7239a47369185283e454c42d88611d724eac85e8cb52b92546c9c496789f1b4554735914aaf4724042b887fb27fe5e8c9725679a952) (ReplayFast.packedGroup 6 0xf748e9550d8ffa5432a55c90b03d20f7490350239ca2394c8114f93950e3e4a78ac4132c85436686c8d00ae3f451c65a5629996a4f6ca0191d6a7d35c5c9f49628a697310c4848c811a5e30dc9f08c4b191258a465193db193a49dc93d951b295258bc680943519625c546548cab28061e1cac596c926965c7a9f3c90d203233f49f38c5718b23c54895870d1856579c61a9271189653fcb1494aaa7cf243480c8cfd2e2e328493b94ff24fe4f746938d172952546c65a93db28063224af493e6a95749fc65094ab27b9486e5bf96769b830fc41f5891ca52f4a84ab08cb71eda49ec94b534b9a5e4aa49a5579ba4660ba4bcd4fbb9f76240a9dfcc2b21da5c24b1490e0aaf30bbc7f24e29a6a64e4a8cdd21716c24fc2b1bc911072258daae8cc352e955e4e1ee9622a41b48344804e67a7564d0aa33ceef29821b0ca3351b7a36e2432a90d4d92a414316483890d12160f7415d90c4a98f57ccb2096daac2730dc8764dcb827a2412ab0d5612e29429e48890a71b95548620987b4adef24042dd8911219223fc2fb975ea32f465c483571da1625c726fac14311fd45ee9e690e527b25aacbb88ba116fe04b4587911cab37566c483912b12113a9675289089dab3b54b1250d189ca4b4c47f4ebfae365a428fcd6291dab310c625504d91f601b401c8fb301124132b5ac90706ee57aca5892ad2d693c7e48382691e3d4d2e6869336a3bb15c43338913219642d48f892bd06062442768c90d0ae222a443095869d9347c4ac34ec596be2da2760cd2f1222235c489899911a6235446c861d228e325430f8ef30b7644a458794391f2a23f43338ec31d821eb43c8871f0e1e1c9439187a9197a242c64092f11d8a242c48889130c3e187477988fd0eb641ac7648ed10ef247749a5821d2bea462476a88ff208624348c8916b246642c498f915f294a453c6e785f51f2e52ec8fc4ec58ec650fc3608ec51d7e43444878d0f1a420874afa82f707164aa4a5e8f51121a33ec8b590b123e2457c5af8b75033a495492f8ba1229e485c47f86832d56506c47d8a9f24c645ec7c08df52dd65bdaafad2370ae224341ee95f4ac4f23f4431923eabe3119caf84f8b9f16589c592949ea7af4f5c86c4e2d9c5a23fab3bcb5f12025724b3b912916ee5a4285ad0b1113242d2767cca124ee53fc9ed8c9d1c4a546c68f8d212cde215486cd4352a4a32c2745c8fb153a503492353d9ad4a3d1c7c0566f9efa59bc9ec4db1ad223d1c7c753d585f207ec9ea54c3a1e224229bbc90921e343c49bb8903298636c44858e8b2136244410e90d9120e1f2476788fd1c9e1acc87887fd0e1e5484485870f043a241c40481352c2624143ae94c6aa43548473397930eba574448054c3898a4b92767cecf120d3a2e6d8890b1d1624441c592332c6e23f4a61931511fd530e4828fa111fd36c6878937712061fe44898ff31b6213149728e8b12220e2c91994c31202466c10e8e291ea252f49a788fd276215c49ff88f92af25e0c47f519b920243c49bb8903098a4b9448887fb120e466c48291a7026223fa8cdd4db1221427684e8ef3233648b49df54c39202530c87990f126ee240c3fc8913098a4b9477a8e8b0ffa1fec6e08e29297a23f487b89052936486a6e0d4c3120e3704878937712061fe448984c525ca3bd448887fb246623f48d3857110c6241487b822703f60a04a9e931923c937066e088fea43724142b8866725e2453c2fb90caa987530c404880d21e643c49bb89030ff2244c26292e51dea24443fe87fb2436426c113821d21ee241c87e8901120a116c3e287d11146524c333949b25e245f446a914f1db2564a90dc80f101242c487990f126ee240c3fc89131fe636c426292e51dea3a2c90d891107161ff43fd92332c6e4d3c8c98df11f4648641f883eb2f9a4c5447f57cd92024ffc47c8911120a526c33391a711fe453c48380392b9e43e41be83732c8e52bc16a97cc9db33b64758891ea6ef3a2c90d8911071636c486c90f10ff2244c3fe87fb24664ddc47e8e691e86379448290f302ea5d44a4d8901269e464cbc48667229e1824aeb89010cce15c448889c12bc222b486f92e50e8e1d2cad690fcabaf575c8f894891f45575e47e89010cce15c4bd190cb1d2e45b474292cf2bae3a42734c90b11fe24447db8e68a6ef244c1fa89111c524ddc483909b045a089cba88fcf1e6e4874392890b21621f24b09875d298e1ef4aa3936a9d173a2cbd492e50ff2244c488841529b236c497c90f31202524c72a88fca5f31fe448990f11fe63a2c3fe89111b621fec20a890529364be430497c711fd4be648994d9082a4be4879860112263fccbe388fea5f34be472a88fc9d175ea497287fb0ffa1fe44898911082a2414a4d90f112063a2c8b985bb120145cea6c8911082a4be48b988fca9bb41cca834e8b92221054a6c85fd11fe3a2ca4989009d1704c447e519992224fb48cc57a9a1e25ea43fc8913122243c420a8e8b0ff61ff4482949b29b253748f68db11202199c72a88fcaf53131448154dda1e23a2c3fd87fd0ff2244c4888415120a526ca6c94dd0c725042a6ed0f11d161fec3fe87f91226244420a89052936536497c94dd11f9486e4888db121e21fe448987fd0ff614ac90d97a9285656cc9728e8b296a38daa15d7a9120e486c48290f112220e2c3fc89132466)) (q (ReplayFast.packedGroup 6 0x49dca7f93372952546c65a93ab228e217475151eda63e47b298dc91305de44f4b725101a30642c48804fc7aa86067c8f657a391ae2444278910ea20f2d7c9f8555faabe441aa1fcb5f16d1571e88e8b7ea2fb2ddc5bf917d2b8d437e86f9146aadf0aec10d973ca633242c164805f29553f2eba293e89f535724b209676ab272ddcac98902a44f30d4be65491ad265a0488e55799cea39c485954cfac865f248c78ecb1d4d47d68fa88d92226244296ccca91956579c15682a725b157ae485890703d2474caf591051bce533a90dd693243547d648891f52bc2244a8fac9091222241c10e8df5027a04c447e8fa123ea30b459292571cd251c459693d92e6a49845d08f89161e5c6c33495792ab60504ade90432922234c91387ad197a3ea417b890f21123f2a913d4911ab6241c4888909043a410c67d8141026223f4ade8df5027a3e8448591f51dbe310c6168b2524ae39a4a388b2d27b25cd49308ba11f1244ac9358c81208213c4587971b0cd255e4aad813b12b634bc64a944111a6489c91982f706060d9448790891f9632f415d87a52e7a512447d86810a3a1a0c293904712062ddc93792bd2d565774b8b8ca124ee4c6485b95490ec23b0c79994251e3a09bcb4995e716fe32d4ae48f34a44f241c4888909043a410c0a0813111fa56f46fa813d1f42242c8fa86692af2556c09d895b1f5232f415d87a5244e1a0c47d956f2e7a50fcbab97a2a44f2424488821d11fa3e8448591f50f4a5e247f08eb10ae24ffc8218edf0cd2556ca208903244e5f247e385272636243c74b92e51fba243496a94c5231e4f4c8104f35a4f64e2479a53198ae24c64a6f901525aa480c98291c31e7247948e84fcb9a1a243c6ad8cfb1886241c484912b24d632048208911043a34bc6168c95243a230c7e5868311f61824489890711fe410c4898907121623fc48690570ae2477479d88fea3bb34bc8ee8cbd05763c8cb9e88f91df6534c77792f112223d149ff83910606554a8eec9130bf617fc483890d23ba06041fa85710cce23fc01c860721f243248658571102e205440691ff204e542c8868e2d23563ccc78c8e7b23124df41378269243e435a864c90d0ae2199c2fd86850cfe244c1fa8d0d121e16ec8648c81121a415c33385bb0fce3f7c33f86851dd64eac483912b185a24348448cfb0d062a7ca3888ff164a2cb49ec96c724ae32546ad91290c9a2e847628c431e913f7e7ef94db12213f7ea4994c11fbe526ca0850c9a192228c86550c9921a15c4979891f2466216c7644fcba42e5aacaee97171942438493b938929fe5c8cb348fcb2d2548766868d5b19f6310c4838909225649ac6409041121634bc616890324de5aacaee97171942438493b938929fe59a4a8d8cb5195232aca0182a9272648727d4c911026237d4abc88fd12b6241c484821d2f123f84758857127fe19a48c994432922356c8218cfb028256f409e8fa123ea3b7c6218c2d164a495c7349471165a4f64b9a926117423e24895926b19024104aad8b0f027634bc64a90f928823ea434194d32192485cb5595dd2e2e328493b94ff2afa42c48af96631222241c0a08909026223f4ade90b122be486410e895b23260df4bc48d5b208633ec6218c2d164a495cb9a9261027a2e847c4912b24d63e8464090410ae237d469795cf07d60fc47cb96eb241a371c6eb8dd327124feca52916121c238ac68795e5065a5072b31c90f1a1a4224b3190e11dde4e2477d96eaaafb534c47e85711222241c10e978927fe464c6ad90431a5e55f44838911043a464c47e95bd1f42242c8fa85710cd23b04b7b913328d645b48658239046a3fac2fc933323924742abec90f2cd24b94a8d930b196a212c8a351c98f02577a864c5fb23e243227d4cd5b1216310c73486691206489cb11940d1f522d7c2858a872391524648895e191ae444a90ecb5f21fa4d76b4996de9f97546c6db95e7196946ce15493929d8323f4bc48fe1120e24448c99043190215c45d08d2f192a43e43348ec11d2e432c4818ea923663bcca618ecaaf47243c47e85712f124ffcbd191f11f96240c9ae94d3243a4b5497291fea633211498c57a391fa15c433497a32bc13f1e46b82bb11fa244417b82212f123f847e3857121f20fd408997c91f9e3dcca4891ab1d820774abe8f3923424ada760c8fd0ae219a486596f7121217e476051b39a1e3e8c67d8d5b05ee23f42b88c2d120e2c94b9a925707ea044c8f88fcf16be3a5c8d591b326225d5c5b493fb26fa05a4b618c591882451c7a4521d8c0618143b04e91a1da58aaad6c8fd25e245a286fc5ad275557868c78ecb1d4d575e73a8e7123153b8e7719226aaf32444abc88d9222555e64838911121a0ddcabc92c7043a2422734ca9f0a5e2a729dfcc2b188624245af8c812d22571cb2895dd208259dc61a93e918964efc87095f32d425a146e457cdab8a47e2836c90d10c615c4a40906d25ca1aa48c84df18ad6427aac9cb5f266243f29ccc46327324a5276ccb7716fe240cbb895c72c8245f65af9690a1fb59dcb2095c8a1c3320487051e5815e581a98cc85b231d48c647e84631222242c33495f51ed6243443190e91fce462c97286a91cea48c28d4c16923513dae82182312955589e47e85712c4d5db60be95169ce739ccbb6568dad1a34bc7b5528fa51e11ba8e9c90b03d2) (q (ReplayFast.packedGroup 6 0x4782b1cc141250937164868e97203d5c4e2e388d728a95b3e48894810cd25b3c48185bb2ebd407e96a8f64ad9f2444b678c95197a5204592890712123d145879439121623f4afa8ba1043a0e44278890f0cd25d7c6fa813b028243cc2dd85c70b861714aa78fa3206a243484495ad1f2e407c54e9177150e3e2ca4f9712a03f243c486908928725c6c7c09713a4ce4872b67c13d122145f6b49917ca903520487985bb0b8e170c2e2864112062444b6790ef02825c4c80f90732a0d407ea2090f9290243cc2e385bb12062444b67891307ea044c6ef941d285a37fc483813111fa044c4848fa11f3a0874485901f1bca07e41b48ef11b8a52c2b89c91305ee104cb8956cf922224247db94810b76242c48896cf0b8e244c481863f0c8217142e1866929ba3c5448681312c4d3b867709638a7bb242c1ee95eaad9f242448896cf1f423d1447e56cf920e24248958c2d2902190c5d08e6928e22c9459693d90b7649bcb558c432bba3204b8b890b121e5b3c844926720ce5d9c4888903072244f410e85c71ab6244c5bb863f0c8217142e18669192a328493b8d2f1e8a23f4587955b2bea5c6c9ee8cbd08263c5413e82bb19f656b4b9e88fb0d0e1a04a0692971b6e579c65a927b2cd23db46588c9d1912564c9c453dd9e8a2c3cb8d88fd1a5e328493b8c811a1a51c459693d927ba24244838f45161e5c6c47e8d2f1902242c10e8d0d121e51c459693d906ee07a4a1f8b7f1f524e2464493db193a546c78d966f286a32c4ab08ca91956500caf391472d660aa49c98db5220a4d6caf98dc305923e4a9eeccfb29fe389493f8c8927ba4e246938fa91a2e2dfca5496932a3636dcaa28f2f19693b46483821d2892465caf89442a52f33ecb8d8c8112162424686890f1ab65a4c5bf8fa9271232249ed8c9d252e49ecb5996692db63db45438cb1195232acaf3877d0f0a505c982828d1da2588c91992f2ab5b23f477d83032f1256b2b67c911121252043218ba10b8e19042dd96cf120e24341bb891305de33f4484912b1cd22c94a388b2d27b2499c93796ab185a419c62195dd2ece240c10e8d0d121e356c5bb890b190243141ee9717197a3254aca8d2f26c23b3c47e8b0f19125c6c9c4943f2b7f2dfc7d4514191f64504adf8eeca68708a4b1b520b8982482aa96d52d190241046ac952d26863204b8b567dad4259f2a40c9111212520489e97a323ea04c434189031222244c33488fd1f42242c86886472c4e24341779764a1a343444885481922204c4a404edfa95e382aa40c8fb121224441c897a3122647d487c8669288223f42318fa1121652042788edf1212244447e8fa1121647d423188fb2f46244c33484f123da08a413e8e3b0fa647ccb2b8e731fd6128c918906d1212244411488fd07220bbc78c95532af141b6486962725aa191c324906ca3db23f427891f508c619a48f6962710c615c43238e6b0b22575c8c594c129ba3ac489b94d31dc547b6484891111fa3e8448597a323ea2434a0d931b1206534c8f686472a2147b6a2090f92f46244448488fd1f42242c486891305de506c98d890322522c947349471165a4f64b9a921716ea0f7467e8cbd09e23204587971b11f6356c62191f5192a19a48f6864d1742384cb559651208252cc68690ef25523e8c6159219206a577419496cb03ce078477696eb16be375c6e9934b209657ccb48954527263eccabd54b39212244447e8fa1190239a4a3897a312162434489941b26362c9459693d90cd247d427891ed0c9a2e847099735242e5aacb28904111a6240c342867f19fa2c3cb8d88fb1a5e356c6218c952966475404f8089014e3dac14097829ed7244c48583dd240e07847cb51d58cd239a45929471165a4f6464a91f51212310cbd18d5b1a5e2c3cb8d891111fa3e84640890b09e233f4a2090f9121a244ca0d931b120619fc34291ed11a619345d09735242e5aac7099651208252cc46187d311f64754bd18911121223f47d0890b12263dac14182811f2d3dae2548feb0cd239a45929471165a4f6464a91f51212310cbd18d5b1a5e2c3cb8d891111fa3e84640890b09e233f4a2090f90722243448982ef28364c6c481867f0d0a47b4469864d17425cd490b96ab1c26594482094b329a644a465e88fb24ae3dac81a8c2b2af22174aa993ab044e04ec7768b5f1ba62da48b0904b04a2036462b958b1e9147568ea80e120963d34916970705060a04bc157079fe65e8c488890911fa3e84485891328364c6c48194d323ea40d46e99707044e3e5ab83c91105de0e4482195532f065c1cabc933b1d393b7e48790ef05ee506c7d18edf04520b649e587d32dfa3c64a1495531fee595c3d8944328013b7e47e8f19197a242448888fd1f42242c48790ef2f46244c17b941b1f46343c2788c81164a39a4587971b1a5e356c62191f5192a51c459693d92e6a19a4b1391ed121a3b7c326976511a60f74883903525522e844818e132d5630ac33f96512bba410473393e727325baa733c90329a619a4b1387d3197a2c3c47e8a872cae5244abc972310ba4fa47335399844e54f2a40c66911b2104c20a95072eea520427887d30dbe1644a6092f1273244dc994922d2ea954462c894dcaaf31f4c47e84630cd255e4a4a8ea320e65442a59c7d3197a23f42318b0f150e52cc73994912b1e5c8cba293e91942) (ReplayFast.packedGroup 6 0x4284a398e0f1a5e3bdc8bb95d328ce2a749ac97212b8e5b8a9dfd713121640d45d0857110c6199c65e91f12b0e34bc35486ef2ba64efa98dc8fb22ee4c6c1818f96a63744f48bb971311fa15c433390e910c63c647f081411f2e3e8c98d8efb23e2574cac390cb1d2e1abcba050b5a16a3cda9dfc90b277e44f47d153bf99f63e54b63926118563e246ad857110c642248f896232b0e4ecc3578b5f1d2e2ddc9378b691de62dfc9c293be9d0b199c43185711e6d457e48185bb1216420c4879713026223f433388630ae2415caeb90e929825cfc8af828305023e5aa5fccfb1a5e39b28afc903118640d49d9915f246651cc707946723de3bcca5f8e851e2d4ece858958727663a5cab6542f9ab657f4b34575b96be5d6a8f7d4c123dd55deabb8b77120623e4485827d12124f2c54e88fb18863204841890f1512494c27e97131ab657f467d8c95285e1ec446988d51a5e53e46fa8131027a23f45878ba10cce218c2b88f8b24ce575c874909f24de574c59296092d564b84a4f90df2ca214748208ab524e244745bf8fa92e8a4fa46508cb524f659a47b68cb1193a32249f094c716be3e3aa17c8f91212420c487942f1c9e394c09891a6a85f242c13e93cb11f613f488785c30b8a50c2abbc90b11f209f448493cb210a23ea841c911210655dc17b942f1212240c6f288d70b8e0bdc481811307ea569ca2a88fb2b223eec7cb542f921604c4a1788fca1072444841813111fa3e844844f61a89a519a841d08311fa15c433390e910c6575c485957728823d8423c928d1222523c6f292e911ae52344018f9b25d5523e5449253161e3e2cb63921716ea24241cb8f9524c22c9447e85710cce43a4431890b0b7644a465e88f905ee523c84288fb153e490c8bd9263207216eca6194d111ae2004401949b221d40e6a46903929a20caca2694db29825cfca3392eb098a54dc78b92d5213a3bcc35786c11c1e3b0c8fd92a90f3e1e2476654d19a1e3204b2890411212310cba293e9283634bc47e85710cce242c2dd8c95194249dca6888d311aa04ec6fa975f1f463f8433f971d206a437c74b8cfb27f653fcb4154d1a83615c4333890b0b7604ec8878fa30a065c74a6851c7ad4258ac8e396851e3a5d82841c13112215a0e6ad9682a91b16ec44c88d7291955de4889577210623f47d08908a4872a2447c93cd16ea490a841d083121155de48888f9121609f4abb909307ea240c9658908aaef242c13e971d122240ecabb890b04fa5c74488903b2d7e242c47c92cb12115afe4818de51102200cb5f88fd0cce218c2b8972521d24f1c743910eaaef55dc8418908aaef23f433388630ae2575cabb8ecb1d4d5afe8418908a9a33a5c96794d0a597244413e93cb210a23ea9e5c22927953cdeabb8ecb1d4d4786a4084f123c216ec9708910a3c3240c48494e907ea244417b95ad0226506c9ea92bd23c23cdcb0a890aa3c3171c8f04ebf91fa2c3c9c28ebeab5b4074b0a8908a03b13c4a40901d121653a4ad6890d2e264b2c8798de51221407648185bb24254b2e278948124274b8448855ad92165204ad654e9921224447db94e8a3df54dc77756979bea04c4b1352dfac563222a74d4e90b8a520496f8910adc733ec64a9425228e5724938974527d25b8aaffd0f30b8e57fab14cc431212320461a922718963284b1492772d2d4b7e27892e09cdb3434487914720a25a52a74d4e9121e39b42e1907325be2444a7c81311fcd4b7e96f890b1cda171c48985bb1206243478a8910a8e71b7c38f94729cdb5204334975f12214b7ea74890f290219a4a2084f10fa6244496f88d92a0e39b436f95d323de067c20a89132426569c39092cb203a3fccb5f52df9222520433492df0b8a5d7a96fd4e9122219a496f890d1dea170ca6e864f0262589a77ad4810cd25d7c48852df92165204ad651e189e2235cb7e55ad922256b487985c7206a244c14182811f2d56b648886692ebd486e5bb921aa06744747a39692ad9f2a747c088fb281a50f476cd47124de45f49c088fd161e447476c54e9a9d252042dd89110cd25d7aa74d4e91bea2442a74c90929d25b3c8198669290213c448995ad120e5b3c15d9033122609f464a890f1206478448492df19f62434895821b1886399477a8e531c9e356c2788c2d290219a44888d2f1e763d14a2188fd161e556cb0892c71f5a585442d8861287248cc18190a11742453c8fb8c81164a4504b9e943f24ce23543cd87a5153a5b1ca13926b26425c6cb55904125aa5774b8b8ca124ee3b44a3e93051e7e579cac98cb51e6953a6b0a890aab5b105caa74ed18bbe228c9db8516a5bf244c96f8906a87f3e047c58a9d22ee2a1a8f0d033122613c4b678907121e5204334890904364784486943f11b223543d887ad0f4a24446978f3b1e8a0e4447e8b0f2ab658542b8890b04fa0aec768931f1742453c2e185c52ba656b4a74973d1e3a241c484912b190230b46219439153a3e04b6394272d565774b8b8b771f2a509492f8f8924d6410447d940d2d9e242c15d9033122609f44868571121e422410d890309e2520464a932119423bcc93b8b251e0a4a5aa1fd48109e250fc8a54f058b5615143128f04a87f04f448851e192264b7c483503389e2520433485c711ae40cc09f8660ad9f5b3c48989110b8e5782b67d6cf2c2a24227fccff91132))))) (q (q (q (ReplayFast.packedGroup 6 0x44a47df52cd91f21f3496653df99fa24346ad89131916328c65a951b29524f7c68094352f9a32c2bc9c91304fa5e4aa41c8f908be520aa03ce7b280d4a26aa296909e57164c7954f27953e2c94b8d5257a4ae49845af8f269bc7378c9448422a96b16ec34194b4a94f234ca5357c3a4a62cb4be19247206656fa979d62f2d753b9ea198ee725e53f267e48f9cab474e14ada95a2aaef1fa43e287b89f073e0c6d8562f956a157455953dfa7be5364b1754838aba4ee29c8d5f129615efe33197bea883396472d959a9d4b36cc6da8ea4a44b457c9128721122548968af9164aae31a0cab892e0a2cb244448988990b8e235c8879165244a200ca4d515f9222457ca208177028242844848391026223f47cb93910ae237d43338e7b02ea3edc4858fa323e243cc74b90cb1fc23aa477994832f16564446b97652b0e1abcabb539190c65e2410f8906af875f0c7c554419206520c8428910ab47568c9c953d9920644a45ba969316fe422c5af9690a907457c54f8a8911f2494ca4193d92d8e51045af93f128c605c45d0925b16d205d40bb896111f64f3448890f327222424ba88c9525a223f458786670ae23e849fc890b190243f471d954d197a4104aeb8909122223e48af90f311f651040bb975125a223f47d0890b0ae2199c1c88175028239c47e095bd2c724af4b4e91f12f124b1cac894432cba561aaebc9071856218c91395d7194249dca5f85711222044c17b8f9729124f540fd82812986548c8f89090a97f243cb8994bf06063e5aa5fcd5b11fa218c2b889110722506c9a78fa32dca46248f88cfb21963a5ca7f8ea9297d4b46488813725a258da9c8ca8911f22c94892544191f624448af88f9288224249c88907224604c4488512391fa199c2b88fa110c6242caeb8b2522462c9448888fd0cce241c2b890e9120643cc965891111ae523440188012936443a965d2cb2986415c7b088c329823bdc28184c52a6e3c5c7798ec3245a04ec7cb914325cd4b2e6ad88f9120623f433389111f42242c9658cbd05ee506c58788fb153e490c544925329064f64b63921728c630ac61a8c81244e3e54930926320ce41048948b75279a34bc8798d0f1c9a356c6408c2b044e43dc5af8ba11f1e57ccb868c8919464f6c93b951b1e364cd4a1a97151e9636dcaf3977c9c9b3cec9638fa32ebe43e464a8ca124ee393417b88fb2a7a0dc41ba902926ca3e5ca5783f11ba65962726ccfb29fe393464e8c892e1a5a549425123a246243c4838903161e244447e8fa11512494c54f88f929064f64b6392171f2a4984a3192631856419c640904111f6490c61a92270cce15c487490571ff25304b9f8d5b279a34bc879819d1bea5d7c8878ba1213e1a1433f88d321be49cc5ba8903192a32846218cb51896546c8e38f1b2d795a566db949d2bce5a52bbeccb12f9b325464e5123a24632f29c8c91112122a249298a9f11f2520c9ec96c7242e3e54930915f28c6498c481912916ea23ec9e68d2f043a0504b0a8f45290e410c9c88c81161e33ec65e8b5f223a4fe47c7908b2a9a410498f8ba12be630dcbe6977d1e8a23f433388f92c2a242c16488fb12220504a438fa31ce208748af90f328820bdcbab8f512ebe4efc7cb94af04820df411f90f91ba6373c7d291c523a2591c9038e0701be38fc16d90a6aefb243c68690892e26356c9f090e0ae3f4c647e0565d8dde5972b14cd0d19f63204b2892272082328493b94ff2cd258a4a8d8e5f2e3d529e3e894a6a50b2d7c9205159897a12848ac5527ad8e549ca315753a082489c93994ff2ea539d6ac892bca2bf457cb0a8908a2bf457c738c9111ce239d47a288fd0cce37d4a0f53bf922223f42b88667120e0e4410e969d2f1259748c2515fa2be3d149df95771222242c47c9713250a4efcb89915f1e8a23f4488890b120e24241c8821d2efa4a3c6f28cfb190223e4bc88c43225649ac820948715122c3c7c59089059230b49298c951bea050409e90852b7a2e8493796ab2bba5c5c65092771cca0c0c1b290a122ee2a747ae921d197a4c249cf942f120e451caf38f0128f14a1647d8a9f02824a147a288fd121224448af890711f20504ade8d5b19025e44621912b24d641041c8821d2efa15c43338b0f277e422448185bb1e46530cb8e8dc526793c8e6408907121244ac6168c4311f22a249298f8b2d8e4f3488e960b120644a45ba917b2bba5c5c4858f23197a24441c8821d2efa33ec6978d0d21c22c949219388aaef2444b4e8e649ebb2c94b8d4e659222241c484821d11fa199c9638e65288550be48389092256310c69789111216320461696ab2bba5c5c6508cb524f650bc7b68cb1193a3224ac99388a51f244484289029ccb39949478f5c9e4709f479153bf922237d409888fd0cce4efc8af8911121e04c4485957711fa199c6fa82f71222241c4848f5f1ea211e4a2190fb1cca3d729dfce751ce2507aabbc13111fa04f46fa90851206379498dc8d72ef55976732965d1eb9457e8af8910a10740cc5bf515fa2be24247d0813111f9457e09888fd0cce218c2b895d722be242c841890f11f24c6cabb9083121e5c4c6ad890918862a240988b0f11fa199c4318571164a527caeb90e91f16457c65e8c811216343492988f9027637d40a0813d210a46147d18ba116ee49bc93390352d56594482093bf2466) (ReplayFast.packedGroup 6 0x244c46c8d2f161e32f43758141290e56f4ad8971f043a3b4c67d946b21c24bfc99a51ef985630d46258c8128722a7c7c096c711f64f3488e960b1f2a49847df92632ca241044618d5b1a5e32f48f78eef098a3c5cacd91472d4249cc6448ca327b6546c91795c1286a32c464a8c9ca55f0c0c7cb5335a4824f828efc78923bd45ee488969d1222235c489890911fa3e8448588fb11b2243ca0d959118862c3ca1c8a9f1f025b1c90b8b750b7644a47ca926119022c946ad88d513325be443185710cce529c65e9627213e461473d8a892486484c8bd8fcb1856498cb288c352082312c97088fb279a2a7c47e89111f42320459288d91a5e2c3c33f864d21be2e8493991c71912328c9ed951b245e4cd4a1a8cb1192a3272ac8d13d22ee4ae2909d12f1226244417b941b00723e844858667290e4aa47a882c9242656f437794bd047e43e4bc194af2f6e017c8e292071f6642c47818ea7236d490647d93cd153e2d7c92056f9adf22442b82c90302265c1295cc90f2572564477656f9adf23d1495756f992261c848b252afa55e240c2dd8b75161e50e447e86672df2243c17b89072d4605049e6838d1a1e30b48038cbd1e3204f409d90852ebe2e8454f90f9164a3e04b6392172d56419c484821d1f42242c64082c9297a3e8c8208f97295e4c6402f8cfb23524ebc837942928923fec697910f2226356ca378a891c1644746dc95452e465aa4bb08c35244e389487691c7191146a648388fd1f42242c1648039043a15c43338e051fc2465cbdb8e0b1f6609bc8d452af91fa5be448782f72d4624247d09591121645dc7cb56a391f613f4b518f452df2243c17b890911f60e3447e91e11206442c957890307ea044c4838fa1121652f41648667043a13f40a08f19027a04ec7cb92bd26363e8cb998e4b0822103c1b4954f07b243e46ef942d1f92380ca2f56a39226171c46b910ea29713f434388d52295478647d87ed23a652d48f0915eadf33d1448496f911fa5a8c78c90f111fa4074481944d118616ecb898913120e3e8448594bd0592199c01c814105ee08741c8813d027642147cb975f1f4652bc02f931921f219fc99993af20de218442d942928921044207910f2926526ca3794c10d86382ca4b810d01be037479491ab02c237fca238dc11e160f64be08fef1f9a5062999c903118623f42b886671cf64404424883329e24ccc905501dae26244c48388fd1f42242ca5e91771f2d5a8e7a296f9121223f47d096a311f61fb4b89891323a652d480e915ead47240c47e88fb1e325c4c48982f711fa3e844858f4307ea044c48394bd059215c433384fd21e208741c88141027642147cb92bd1f465ccc98c96a30822103c1b4954f07b2512487c86810d0e377ca168fc9232a4424013912f1c0a4c14778941f10c2216c0b1818f1c0650cc8d68f06adf33d14b7c5101a202463ab7ccb0f2872241c48496f9027a421479296c711fa2c9454f971b0cce16ecbaf90f920ae230cadf81411f42242cb89891302763e8c5d08f1900724f341648c811a1a44ac10e8d5b211230b48038cbd1a5e4954a6c836924fa53b4a7b94932892526c54494c11df61b0c81994971f2e582c06c917726325aac9c98b752e4633ec8339761186a489c8208dcca4ab34bc5879439120e2424b7c813d210a3c94b6388fd164a2a7cb8d86670b765d7cadf81411f42242cb89891302763e8c5d08f19279a32042b88d0d1ab642246169007197a5c7c67d9255242e5aac83390412d5e30b44839007027a2e84587943912125be48428f252d8e5c4c48988fd0cce15c47d095bf027616ecbaf9255242e5aac833814112163e8cb8f8cfb1a5e19fc3428f191902343410e83911ab6422465e88d3231232046168907200e04f45d08b0f28723c94b6388fd0ae204ec92a92172d56419c820814112163e8cb8f8cfb1a5e2c9454f971b05923434895821d211232f418183652142512462195dd2e2e43849c497232dd65a4c9a29392a3135e248c48e7b21be2d7c5b4972327125d4ab57d4f7151240ccb918c35244e5abc8704dcda1da373292ac14112163e8cb1c85fb23e2432ab7cc9072b7e050448488fd1f42242cb89891302763e8c09e8ba11e320b246408b0f287215c4333821d1ab632f44818b772c7245dc7cb81dd2df22d7ca0b8c9524aa5b0c74f96ab2a96241c47e8fa112160b2410e97131226240c8bb8f9703ba505c0a0813b1f4658e496096f903763c6401c866706d257e4884941f1ee65364481890b05925c04778978b00d637b2aa5cd2f185a241c803906720820874a0b88fd22560e44821978919f639ecaf392711886552c9a455bf921223f47d08c81185a241c803813d17422c3c54e8f8128725b1c47d9085284e5aac833904116ee240c0a0890b2e26244c09d8fa31e320b24686912b043a356c8448cbd18865774b8b95bf2f162c94b8d8d2f243a1044207897b2b264e246448ca327b6389493b951b19f648bcb3783dd03d24f7471a94ab286a3fc49968b5f2a8a578c057971507da4bf4544929aa43b244c4839043243956fe09e8ba1161e2a747c0943911f64214b89891311fa42244838cbd11b2410c90e8b252e35487664a921c9cdb33ec47e8ca124ee53fcb348e6d2a3639ec65a885b27555f367d182f726ee47c46e251d391f613f47985445a88a474a7dfc90316ea)) (q (ReplayFast.packedGroup 6 0x2422b00cf13120e5804aff88fd12264abc47d93151e324c6aaffcf13120e23f42b88e3b12165f24aff822129424abc54e9471161e3e04b63866719025e4415f8c2d27a24ddcac3930516be2da49f889092d3a505c7028e7b2bce5aecb2495511ab645b42dd8b77192a2dfcbb89067208249c467d8c81185a34bc98f8ba12b92489c6508cb524f659a47b68cb1193a4e24644516d92163c4c48382bf1c765f2411088fd29424f442b895ff2b0e4c1433389092d3a3814b248e7b232e505c7f09185255e23ec865916d1d2e3714b188eb51d52142c98f87fd0ff63bcc80097772ae21fb43d68e8927864b3c4599293097157fe485827d057e57fc71094aaa9434ec496353779e2638ec48597c904fa23f42b8866704420afc1c6937729423c64bc48e211cf63a5ca559407299d4f467898e3b12165f2413e88fd0ae2199c4838221057e4abc47d890f071a528478c910b2f12388473d8e9729564f448808909297605047e7943711025dea957d2af22ca3c4cb7c812f1c7606ec04691e106060c146ee90a100da4234b1b890905b200e4b78973cac6f08a448451e1adf24784b1b8908a3c33c4c1148908adf34abc47e8fa112114596489871322c94abe4858f13028204ec7d393cb12115056489872122c938ee78989031c76104ca0a4e3b9c763edc4844e3b92063c4c48589091c76421447d4e3b845238eca0a515fab5a457abb9d2ef2529550e27e95432b3946c6a4991b09e2724440988f12aa2316eca6995112ee543d61f881bf21e95d6e640975b244d5c36920970c9e273c4c47e8911255e5be4333857121d24784bc295d32aaa24440a188fd122224247d0890b2872240c8bb913d228600e495786672df215c487491e12f0a574ca2b909f1f8e3dcc0a090a11f463bb4a728fb32a1a3834a60949b22ba4112aaac8fb09fa443a789c9130e424592a86c0391ee63f1c1c8950d1e2604f49b397772aaa3bc2a1cd6f911fa199c2b890e923c25e14ae98911255e415ca4d910ea3c323f448889091f42242c95796f90cce15c487491e12b2223ec706943b0b2250e28f0c91102864782a1cc5c32eed478648488fd1222240c8f08039279a44a458794391f2a2dd492f85bb121e2c947d08c8112160e449578d2f2df2218c2b88667294e32f4b13909f230a39ecb748fc7151244bc54f8f8b223a490cb63960b1f7e498caa690410282310c7e592a90822103c7fd84152fa2356c5d094ed2f7e43e434290df2f6e43bc939946f192a30ac6508c35196a312cb3691c721b94aa647e8667120616ec488975f1886244448488fd1206478433396f910c615c40a08e7b213e00e44878b251f42242ca5390f90cfe1a14bdb90ef21be3e8c64a813d121223f44888fa11902240c8f08b0f0cce5be4b1388630ae239ec95796e9153e490ca1c8a891f165b1c9e6911d2c163efc7e58ca1196a44a47ca8b7524be498caa6904124e616ec7e39185121e34bc8748cbd174253b428192a9185630d462591c719123274658966d1ab622ec3909596a8df243c17b82c9043a52f4776805f28de471470580df01ba4d0413481e320ea093a954c91105ee242c9548f5105921bbca5e823f2f06017ca3792071c1642c47818ea722d54abe4888143161e2c949578a9d2e365be447e88d711b224244888fa1121658244818e7524ae45ec65e93550282244446b891305de23f4431857124663d3c17b8305060623643339627244a2a2473d9185161e50e454e8f812d8e509c87497852ba642245bb89030fda242c6ad89991a5e428495e8fa31dee42d4a3395492a1a5cac64a8ef32e4212fc7498e8f223a3b64aef864d16fe498c4188ba11f52460cb629628a6ab24443f6813b11b2506c47e866710c615c473d90e911ae24447d0890b1cea5e14ae989132eca4d547d1914323e23bdc9728f36a55f24440a188fd122224247d0890b11ae244cb04890322ee44f48a1917b0fda5be4957935591fa199c43185711cf6461487488d711b224447d0890b1cea5e14ae983911226506cbb28fa323e24d54a298e850ffa530273ac9131222243c17b8de5283639d2b04d17b210a24428bdc91102865be447e86670ae243a448888d7122624247d0890b11f645ec48195912f0a574c64a9177227a450c5878a9f1f0250e4b63942716ee3e549308b252e364f3464088d910c6529c65e9627213e461473d8a891db2498cb0489111f42242c4318571028256f4b8f96390dde3b22b04cc2b2c12244489e8fa11216235c48988d90ae2199c17b9489267a5d94be65609a0ce410495788fd12223e84640890b11ae356c48988d911aa266469785710cce506cbb2931f1f462e84b0491f12f86489c8658e971d5239b2ac8d4892b2145ee48881432df223f4333857121d245ec82b97851dde3bdc2dd890912223e8448588d71226218c73d91ef227a4abc46b891311b2506cbb28fa32766588a8f7c90922f6310c5879439153e3e04b6388fb279a23f433396f92c4e2a2488e960b10c615c473d918521d2415cbc28999298242242dd91291f2a49844888fa119022c9446b88d916ea490c7df91ef11fa199cb7c88630ae239ec8c2909f2c4e43a482b94c1118616ec48488d911ae26649bb92131ec21314a9b8f171de61b04357876127521e7c8ef51ef9f96498cb288d0d208247bc47e89111f42242c1c888d71ab6) (q (ReplayFast.packedGroup 6 0x3b4e76994c1292a2174aa993ab044e450c93896eb2eb6374ca7f8c35268e591c625951b04a240ec62b967ca7b3240c894947116ea3e544898cfd027a04c46fa8ba1161e37c47c48b251f0249acb8d952727b241049138c3524e24d1c62594ff2a365a84b3d507b9902240c894947116ea3e547c4906720822c3c48696670cce242c67e911d2e46489c61a9275189653fc8e38c89193a42cca8d903b1a0240fc654907b1a1a475ab8fd4872e3d4cae7a3932aaf1b440480951079e32441a96cd2d91dfa5e327f2d1a71fc956468808f90a75b089c9d6510791f6244c488890b220e564448451079222244c485910705060a047cb508b96ea2dfc481912911f64f3454f908b16be36c2883c9030b76244448788fb1e262434333890b220e36cc6dc8dbb121254740f095a122de43e487794af1c163e5aa8ec8fb01b216ec4888f13121a242c48983dd0cce376ca8e95a122de43e49c794faa20f34bc5ba8a9f28e2240c8948f951e26243448790191a1e244c48892af197a242c1ee8c8119fa04c45878f812d8e441c98c89092bd230ac932936503c256845d08f272d562364a3190672eb60a2c8208c95195249d49a392072829518e789890d28e23e04b63890f220e2dd448191291f2a2444485891307ba57a461592651a5e406468792af197a320467e88d9206a506c7cb94632dd6325402f90672036410462191d69e4f3204789890d153e51c448589131222243c4818131161e3e04b63910716ea44a47ca83dd26322424af48c2b24ca4d940f393931e4e5a4c7df9067208234bc80c8d0f255e32f467e8ba12a225c8c5448b25186a489c92097091912400a903d4ff2a3652a2ad0c913082a506cad05003992a59fe93a8c9d29fe42ccb3f551f921a428c778951f06d2400a9b2cf13121a2a7ca38890b0cce244c48888fb121e240c2dd8131161e3e04b63910716ea44a47ca83dd26322424af48c2b24ca34bc80c8d0f279a4abc65e8c8119fa522c9b2805f240e32541628da911b210545d095112d562a245929067223a4104b918c35244e49d4a7f927f234e404c88090e71a4e57eca8d934724be32ac64e82a919124e4cb865365aa3a3e5a6d4c8fb011236a4a8e8913121a0bbc1ee903526ca43d4ad08dd322de43e4a7d80dd01b64e747f453199222244c789890d05de242c1ee890705920ddc0f493192156087c7cb4f159be23bf483d54ab92160b24a55505ba0b64762b41cf2f2d0543967c08f4721c9416e6f0905b29f559fe93f951b2cfd475e9138c3524ea312ca7f927f234e3e4488090e71a4e57eca8d934724be32ac64e878723ad4abe789890d12164abc4888f15210a240a957c90b122609f447d891108264f2c484505ba0b643e48b74fe59fca3e42a0ad1a71f223254a0a4fe5a1ce4402a64d1a7268e53248095415a68e5326a649100acf73224b3d903b99fa2434b2a939721ce44047c89055a0aa5a9694194a920323432940cd012ca9493e09e8f192eed5e366548cab1e5e0ab4153978ca50f49d464e94ff24be49fca8d92872bf6404c69390e7249d37c647e914721be37c27becf7d250152a6a549280acab52a468c50b3994632da93acca124e9497e6508cb69f2b3e5492f52619f2a4982943cd59250d493e6ac924ea34f356c94352519ab64942880cd5b249d5d9646b9764a187430c8805573aae63bbabdfc5bb2f7d52467c09490a6874d0c4885593ab262402bcdc2ef2f35393e72791a6a3ef47dc4824f2b89da3caa8a5d14b1209408e81188f89e2b3c54489516fa2de24129fcd11d27f13f2e7e58908a23b3e2c88e507b91fa579c23088fd121a0ba46548cab2806579c797877d2146396c83d90b32caa4ec48014f83920644a45ba8ba12be62d7c7c1507b995232ac8a3878520f53c4e7898910a1cb4394b525273a08249ca86fd1470b56437a789cf132076104ca0a503ba0763edc484503ba0763f9409892af11f63c4c48582bd2c8609f427e938b06060c1498487ed2076457c9198e3b11fa15c48e994a72f0a218c9778f4f2ba6050447e88fb21423d0477b868711aa4c1a7a0c8fd0ae2199c181890b246623ec85092bd1dee017c7a092f122023fcca788845108e4e8a8e9d2af153a51c447d938b06063c4c182930912160af413e87ed2076457cb21890923a62c3c7c0926f11fa15c433397131ab6325427e82f7190248cc71d89072f2244ac0a090a1257a3bdc02f939f1e823fcc8a89155164a1a1c340971b188649ac8209581185a08a467d93b110b62184a248fad1a5e4eac9c98ba124e245f490d922727123224b935581a202212442590ad2b024714897918b2a8239fc38f92d51d26411a7f2d71312254e8e9d19150ac8740ec789890b1c765c4cb21503b9e26242c9c5890f05ee40ec7f2538ba7163c4c9a18908a71723f49c58fa112114e2e4858f131c764e2cbc997132ad94e2eab6938b2ada3c4c485960111fa199c2b890e910c638ecbe495870d521abcae990cb1d2e5d041148908ae835d049a7839112114e2eb898912ae83427c73d9740aadb3c4c48582bd11fa38ecab697932716585c78982291211585e9639617028204ec7d3556d92163c4cb0088fd255e23ec71d956d12263c6498a931aaadb243c81d88fd10c615c433397c921963a5c78c909f1cf63aa4ab6890f071a15c4be4910b28c246dab00d60124f2) (ReplayFast.packedGroup 6 0x3e1c8338c352b8a3c54a9653ad9f2a243c48889091e2624342e3979b0cce242c9d68dbb1222243c7ca872112163c4c48688d7120654ac48495e91856171c9e58ffb1a5e5e6c9d6962d164a2e845ba90191a1e23ec01c8a9f28e24f343338c8119fa04c409d8df52bc2443c1b4975f161e52bc54490f91f0244746de96c72c163efcb918db726e6419c9138c352ec2504c64a90412e120b6464492169b775d7c87c8dbaa42f32f494353cb9f2a24442e38667279643e4baf53cb9e26243448589111f2a171cbcd890f12124eb46dd8c43174223ec9e68a9f12063e5446b89111212242c9e595111512439459291251e5a5c8c48787211e262434a9595e9185630d46258c95190251c4b6392171f7e3f2c488890f1f2a1c844858f13121a235c481952b121257a46158d0f203232f467e8c81153e51c447d93cd2a222a2487296c7242e2c948928f2d1f7e58b45d097232a9a410493a94ff24fe171c5ba8fd90cce04c46fa975f161e1a148e38c89193a42cca8d95fb1a4e34bc873924d20265a3c9ca8d011e2a40fa7eacfd52a5d3e564858f13121a244c1ee891105de3e5448382c92b2a242410e95eb05060a047cb4f959f2a1fb427e8911255e32f4789890d1216244c3338c8119fa24248bb8f432bb6236420a94b5226e2e845bb87250e461c7c59291b1252a4bc4bb990f30b861b84af693ef2292452c6218e6922e237ccabb8a890d021474a388c951a1a1f44b018ab5248e4394be192671db23f2caa6904124ea53fc93f81311be234bca6455dba2ee24444898f13121a242caed828305023e5a7a1c7ed09fa244c177890f1cea3d0c46c91370e4a1c8c38f917121e646c28bbc9111f2a42144814f9592263c4c486891105de242c1ee89091f2a241c1649595043a57ac14182811f2d3e56789890d1216244c48888fb12123e548bb976503760bbc95783dd028204f409d8df51f2e3e8cb7291431df607841b494e51bfa51744888df50cce04c4789890b121a244c47d8f9522ee3e5c0f082ef07ba050409d96e506d2476c91b909f1bfa24247d1914329ca3ecc95d9765037600e41c881692eda43cca8b936702fe413cb2391452c795db66fa88fb1f8e413c9b3817f2ed9517677880632a865174bcb86e11fe95d96177913d2ec93e567ca9107188648b448185bb16ea23ec484803912220e4454f9471279a244c789890d255e32f44858667190233f40a0813d026204ec6fa91131c822e84b168b0f1f463f1c9a68a892ed22c947c096d3223a5b1c06d960b1f7e422cb3394452ca23f2c6159041186a312c8e38c891a5e54f4486891307ba33f46e98c952a2e40d4b3f836d2a0a45e2a9ecf9722863254a9e8d0d2cfd441e7ca89bf245a441c48489110cce1e7c3c489131e26243417788d92836240c46185bb11f600e41c8890b07ba04c409d8df52ebe3e8c87c971f206a591c7f98dd31e2e3e5c8a181e12676554ca458765264e41aa7cac9030b76242448989110cce3e54a558e4191f60364789890d12160f740a0813b1bea5d7c7d18fc721f253ec7208dbaa957244c789890d12220bbc48488d9283634bc46a88d311f63e5406c890b00c6240c2dd803907222a7c9578cbd07ba199c6408131027637d4baf8fa321f252ac81a8c2b192a36ec11381e12576554ca14948b1bce39f4a2e8ddb055e0aacb2394fb05b64cec1b8905f04a602949e787a91886315c8cf8167264e2ce49ec4dbb827636ec6dc8db311f63b7c7cb4f959222244c4858f9505060a047cb4f95920616ec48886671f2a43e4baf4f959f2a414c82a88fb01b636d46408a9f28e24f3448192af1222244c20a951115124394b639217164a44947968fbf2c5a422caa69041220e230c2dd8909197a199c7898cfd121a04c46fa8b0f24fa3e0c69794fb186e32547f995c523f249d478b94ff2a4a4d1ca8d93e1191232749cb5055922624444818f95255e414c20a951115122a7c47d93cd21ca2c948928f2d21163c4ca228c2b186a3204a3896c7242e3efc913890d2cce58b4aa6904117422dd4484803905de32f448583dd19fa04c41b48b0f1a5e36f46868c431896471c6448c952cfd4e5e81f8d012cab59549cb90e7220241548094dbdaa3e36f4ae550539f2a240c2dd88fb121224444898f13121a242c1ee8667206a414ca9380db11f6242c09d8df51f8e5b4ca7d82db1ba63d547cb9143202e0784a9e8401291638f4bc755279e26244c48894451856243448488fb1216414c64a90351f2a240c2dd9107153e51c49e692af197a199c640813d026237d4889975f17422c3c54486852c5a3e0488e95272e4655348208c431a5e2c3c88e972319023f2c4818b2516ea30d462591c719123274859951b19fa49d4a7f890d2cce00e4489890b20f659fc81d8f0d1a1a340487a832d207e5074797816125b1511648682ef12160f74164837703d251127caca9f1222244c789890d255e32f43338c811216234c46a88d91a5e40d4b8f8c2b192a310c7ca8efd1b6e3a949ec4f9598863c4c486890b1222236464a89132e3e30ac81a89131e26243448882ef12122364a0d8d2f11aa234c4819129153e51c45ba8f950b7623ec01c8391220e4f349578cbd0cce320467e813d026204ec6fa975f17422c3c33f8f89164a3e04a939067208241ec54487d32b5a534c97b8ed311b2426c83995532929)))) (q (q (ReplayFast.packedGroup 6 0x16ec8b790f9293e57d4a4381411f4644a469794bd2c2a39d410e9043007232045ba97232aa6243467d8b5f2a9a3f8491f9041243e30b461a922723f2468c65e90d8ad4f240447f89111e0623e4a6c84152d4e24144d59112a1b3343ca7f90d919123a44af996911b6e5274b414dcb9212242c47f89112c2a372aa48ca87292223e2781c90111fe244c78185c71222578447c52f3a5e657ca781c8ff262a2412872d0e511fd40ae22e902aa01723e433b84630fa6402a987d30f12113afe75f8f031c515516aa29385223d5246a4f9490a61f4c3c4808907249623f4bee88ff120a04f4488524ba49623fa987c91112024c3c879890711f24cfc98f89052fa623f42318fe708265364804977509461644a6e4fe7a67e4c7cbe988fd1fce52dc47c89070fa6241427882ef08c62404334930f21e608a447f839126863ffca8487b11d8d52de65e890111f224142788907296e42943e98d2f21aa33f41778ba118562a1c9298b0f1f165b1c9308f8919024c3c87988ff164a0e44a0d949f1d46426c11397512a0e2d7cb75890316ea466c46b8c3522525aacae2974b20ce5d9c8fc94ff25c23e5c84290f91bae374c47d8a9f29f6520ca7a80e71886568cb6495e718965a44b8d93de9d47241c47c88fd08c61f4c480866920163c64a848ea3289e41cc7634fe7afa64c7c482890d21ab241c47c88fd08c6240433487d321aa402c7f357d3826223fa98fd31f11fd4cfe4898901261e43cc47c933f11ae5f4c6fa9774afa75f4c47f533f920a5f4c47f4f8f950e23e447d8a9d281a3e3a6d8cb2511fe23e447d940d1b614c3e48888ff11f24c3c99f89131202171caf050d5920e218c35490d4a61f24149878910a5132a7c47d8db725114e069c088fca54f40fc95392a0a68724449a18229072237d447e95090ad64ff299fc8ff12124cfcafe89112d2e235ca6c813111fa3e84485903505060a04bc15697920e240447c890d267e19a4488969711fd3b1e7638e94a61f04f447f4e959d2a4c3c779533f92224cfc47f55fd920223e4afe84af120e4e6c7f688fd2ace23fa9cdc911267e23faafec8f9120e57f4488890111fe4e6c37086df11f21f4c9b0931511fa241433b846309e251b29cdd5072735545e1ec83ed2a2d57f6488890111f223fcafe933f09e2171c88755fd922223fc4858901120e23e4afe890d267e19a4b4b56238606588aa36d295201723e4251900aa40b481447e5019a03233ea950d2a128d95b9eb7390b2a3f3325493a532191f61fb49904ee19dc21b043bf876c9b632a1c54e8e8b1b615d2eba591f89de30d4c7784ebf961e2a1c47c8ebf29d5487e086921ea35719b48d589109fff4b4c4885531aa623ffa8d5c13d1e3253b290fd21f2355559e0988910a087244410e9042acab244ca6c8cfd122234bc2099655197a559a745ca871d1623e2bb3d7671daa44ac9f25289a05e48f2b17d02f2c5e579abaed4a92506422468754eba1b63e3a80cd01929d54f86b9a94269b9332a4655940305521e049c98dc8ae372c3cb8d890927c25d7494495f29b93372491d51cf9de616bc8e753dfabe64f7a995d32b1f1538a6b488e291b614f7eb2793dea1b332546878c9d2166546cafd928321b23f928b4d4d322d15d769f096a12be63afcbae50d99a1e243c6938d291a3e34849c18d1306a24362789c9111e263edc484565599fa59544864f139e2623f409889109e273c4c7ca85c711ae199c92789109e273e542e3872111ae199c4858f13121a4eb4a9592c912122444486979b121a241c10e83771e3e23ec01c890b03d20b246fe94751e323ecc0318fc720b554aea95813d122154ae4878f13121a242c9d6890703d20b247ca85c70e42235c33389112f360e34a9594571212087470d9411220a550caf492db2f7154ae4888f950b8e199ca9590f92ebd54ae47d8f13121a243c48593ad120e07a47ca85c712225e6c1bb872111ae240ca9591bf067e37f47d982c90cce2424af48f1900c63f1c8ec8de129f54eb6488813d1f2a4eb446b85c71222524c887872111ae140c7ea53ad922204f44888f9512124eb44858f13121a199c47d85c72f360e4401c890f1e32235ca2b8fc72b3a386c09894932822140c7778f97209a5b046da951e9ddf243c0898efb03f63bbc8da856521464d9c84f56c191ae171c33388fb121e0e4478c8fc71e262434bcd8e1b28ae5b04826806d05b60b54a6a834129f60fbc8da80dd04b257329d6c911027a4eb4b1693cd056a3e5448185c711ae1c844888ffb11f6036448580631b723c4c486952b12125e6c3338131027637d41b4975f1b763f1ca0990f903c253ec16d91db1bc247641668de31ead4f36b1693ad1f2a244448483911e2624342e3979b11f64f3454f8667121636ec7ec822718560ddc8c9562da75a3e5446b89032c5a2c945d0872112163c4c486952b22522dd448790191a1e23ec4848911153e51c49e68c8119fa57a46158fa7056a3fec65e9511151243948928f2d1a5e5b1cb058fbf2e46419c9138c35208232549438c892e1257cc5af8db09f4f24444878f950e42242c789890d11ae240ca9589092bd230ac9d688fb153e4f347ecc8d7120658b45d088bb121e3f64a3885c70e42199c0a08131027637d4af0975f1f462c3c7d397bf15121a148b38c951f02447465e88932d8e582c7df97231a5e) (ReplayFast.packedGroup 6 0x2c94a4f891111fa57d446a88d311ae2e849298f8b2d8e498447c8677043a44ac99e8f191a1a48146168f8916be4fc4b559067272254c498795b911fe410c48688f911fa24447728905043a3c649028c2d150e494c5878f8b2d8e49845d08f8916be4fc4b559067258e0c0c99e8d0d1e064224b0a8c8119f62c94a4f8f3b11ae19dc895956f197a44a495e84a92846564c64a8dc8a57b4c3cadc95311222087447f8f3b258e0c0cab78cbd2086243447c88fd1dca241478c9205185a2a1c9298b0f1f165b1c9308ba11f122d7c9f896ab20ce4cf46868f03211258546408cfb164a527c46b912b257a56d49ae95d12b22310c9c352bd91fe2444987821d2a620504adc92c706064af40dd80391e763e8c91988fd1dca241478c933d20862434afa88f90cee4cc42dd954922de42dc2fd90caa66323fc488930f043a54c4adc92c706063cecab78cbd2086243447c88fd1dca241478c9205185a2a1c9298b0f1f165b1c9308ba11f122d7c9f896ab20ce4cf46868f032112585467d8b25293e235cac98c951b9144a65439253161e3e2cb6392611f124fc4b55906711fe24444818b75225242149988a9f2b923afca0e539191f62a74a06908521ca240c5bb95d1244e3e3cb0995c525be589465e96e70f364e4472d902aa7234c3c488821d2a624cf46868f03208624348448cfb1b6a5d2464a8c9ca05739748154db5abce36d49c8541dabe65712aa4d549120a23e433b89111e0616ec0c0916f283a181ca8591cea72323f49878911043a23e4a0190df1f3a4e44904556f84fa55baadcd5b91dca24128e6c8f91cbe4732adcc9130b8e3c0c45b88d72b7223fc4888f0311f2201c40297aaab8b5714b8b96132d4e5894b73962aae9349ecba44f5ba70e449cb43951b193a52a48d38f91220249d49408f5b254d541e48295072eea1b84b2252a1a5424a0c80c97bca6574cac88e96ab192a5774b8b8ea4ad6f489cb5b50ffa1fe37bc7d156b7a70e4d1cb43951b193a5ada752d3472a3657ec752975d270e469ca4e8e32ad6f40fcb5b5665a4f63274ba4d27f2e92599280cd1a72032404a8b1d163120a3c4c47f549da93a404ab5bcf1b2d6e3df4a20562ba9fe546c93f9665abf651068d39013a4ea44047c8cf912a62404a752d3472a3657ecbde9283193a469cb4390131d4a5104880966524e950eea1d9591ae2e5a1cb1296e72b213726640922716ee242c82094ff24fe469c7c8910124ea3724afd5251992a33ec48696e7193a546cbded7bd2bf6347cbae9250aa2f545c4895163a2c623fa950d2a12d6d593e893964f2a3658acafd8c9d24ea4a9c9bc924d1a465a348094e539ca650c26e4d51b268e5b9c6e496a6a2c704f44884f5ba07e3724b274fd392023c0c47c84a91fa63d6c85f4ee5922204f447f56b5a61e244410e88f91dfe12a47ce96b49e6323e4a748f30a47b23fc09e8910aa8b2a7c5928a87161e527c47e88ff2a8a24027c7ca87153a3e3ca6356419202590454f8b5f12022a1c91e88f8acef23e422e9676ae6b4c0c9dc5591a9fe546cac85019a03233f2995d32b2e695646afd94a92b2159de2a18fc2a6bb4d74b3b56a1992a5a82893d3472dce449c77256a1ad425b9c64e9162a4474c3c10d82bb11f2568c9c9854103c6488c8cb51cd9cb24732872d0e516ee240cbe1938124355906b2095f2aabf557c47c5247950e2c9499588f9248e5a049ae5353a6a640bc778966a9d7f2c945438b0f293e3afc47f555faabe4ee2b49d25321ca5b1cb498f472239488eaf89222a47b48f494492f29eb7189c9815041a0823d6c9138ca91956500c8d9921aad4f584c96f554596ee240c543932b11f2486caa297c2a877310c9c34f0392022444781943b2d4e23ec98a8903082a2c9447c8ba116ee503454e8a87290e4fb45878ee1298e2d7c6d84ee1a61e243c78196a711f64c5448183f512223b84a1d94d9082a241447c84e511fe19a4a438909257e33ec4868c9522562a1ca068a9d21ca494c5d092672d8e509cb558b251d162ddc8418fa92a9a104ca998c81071a0bdc8858cbd1ff6343cae297172082310cb4596872dce3274a8d8f1b2f794afe1ee8f190276050495f8e4aaf7b57ec94191a72026440493a97bd1a424e0c9eb93789c973e8c72553eda7da23faa43c8ff27da23f2a1dcee1121e3c0c48882f7262a240c1fa96a711f623e447f943b290e24146fa8131028223f47d1866d12025d3cbbb88d71cea2422928d27524a25e32770cee1120a242c484919911fd564693a92512b21582e0a092bc9dc350ec4884ee599025a1a841d0e521054c5647f931511fe2444b5388fb120a42144805625992a5892774cee91dca3b82995d253265623fabdecd292f7949466939250a4eb349cbde55c5986e57128d3cd2f234d4936697924cac4b589493a5041a08249d288ed11d2c155a4eb49960aac5758ac64556a1ad42322a8d5d1ab12093b668728ed89ca7394c7275247a1ca2c949238f2d11fe5b7c7a393f8ad4f3c0cb5389111212240c48788ff2e0a5222b53c8ff12225a9c47c81311bea04f447e890511ae53dab53c9111e06243c47f96a712065c144849489a91223fc89e92b8ad4f2424543925311fe2c9499596c71222243c1c6930f1e060bdcb53813111fa2c3c6e58901027a24148428a9f2922582c9308ba12d56498c6fa88f90cee)) (q (ReplayFast.packedGroup 6 0x23e4a9f85bb22255a764819205185a3b94b4e520591fa23e4902859120155a7698795b9122223fc79d969d11f213c4a0d83032ade32f417b8d0d1e06410c4869713211233ec5928c81150e494c5878f8b2d8e498447e953f22562e847c48e531e3253dc9f095452d565534ae8959118864e1a729c8f92a7e5b545d0930f2b7223fc821890d1e065a744888f3b11f213c4a0d83032ade32f4b898e52ad3b23f4488969d1f4223fab4ec8f909e25a7447e95b912220bbc48682f711f223fc47d940d161e2a1c9298f8b2d8e2a7488e9261210a5b3c9318b7712062c9478197132112343467d92c7197a3204a1e930f22563c64902813d185a2e8483390e516be3e3cae2569d91fe506eadc88fd261e2444afa8f3b28363e8cb4e52c7ab7223f498789112bea23e4278827d258e3c0cadc891105de2434b89908905ee343467d9233261e0aec13e8c8111f223eca068b0f150e494c7c596c7153a44743f6943d11fa57d493084f10cd254fc47f8b25210a53a44818b772d9e45349318fed1fd63dc4861886310c2216c7d68f19185a2e848a4906721ca1a1c5af922727563e3c93996a72dce5d2464a8c9c9fdb23e447d940d161e2a1c9298f8b2d8e2a7488e926111fe56e427890852d9e498c5bb890312222c9478182ef121a5c4c17b8d0d19f648cc98782bb19021fb4a1e88fd2bea19a4a9f821d1fda59dc61692d520ce4ec47d68f19174245248728687244e36d4a3e918f260a218442d93a72bf2151c28d93b7283e403485f87931d523ba477952c791fe5a76488930f2d3a23f447c86692a7e56e410e8f0320860e4496396fd121a5e242e290cd27fe39ec972901e9ee323ec3f688f9229a13c4781884b10924b547b890ad08ba1a1cb9a4db5985a3c0c84488f911f65034adc88fd261e2444afa8b0f115236d45af8c9524e63e3c9a396a72cc94ec647c88fb281a2c3c54392531f165b1c54e911d24c2498c61690672b722444177890d1e064b545929233261e0aec13e8c8111fa57d433493b11eca464485893051bce488cb3a8f7b2ba2489cb0994c7247a2e82b09cc2d12223c0c177890d21120bdc6868cfb19024c3c89596132d4e5894b73927b24fe469c7c8910124ea57ecb5996a0aa7f54fc7a288feaa7f3b94482953f1dca2414a9895b9261e23e447f9043121a415c90689111bea396c47f81bb20ae3bfc01c8911267a4ec4a98930f2b72410c486839111fa57d477289051332087478188f91fc24ffc7b98f9d28d63cccae99443289a230c26094c10ec1510e7728905133254c498795b911fe410c486905711fa2444afa88f9267a4ec49ff95d320ae3bfc987891111fe396c01c81bb2a6256e4821890d267a4ec477289051fc23dcc7ce88f911fa19dca2195f12bea4ffc8528c2d0952585464088d511a6266446b8ba11e0650948478fd329e620543c8879526064564ab98eb10b86453a906d20d120554fe485961511fd5c667308e5f11f242b4b8c55d39e0623e43fd87fd25ca574ca60953ea84b23f45438b0f1f162c94a4f959316be494cb6392611f12509cb55906716ee56e447f960b1a1a3964730942512224ec4781930f208624348448cfb1e7623e433b912b2616460c85893052c46417465e930d2b8a2a7c75f95f2a0af396c488933d276254c498795b911fe410c79d88fd2bea3b9447c867720ae244499e93b12b7223f498795f511f219dc8ff8df51cf547fe4888df51e0654c498795b911fe410c48692d51dca241446b960b12224cf49d888fd2bea23e433b93ff23fe3b945d08a8724a62c3c7c596c716be4fc4b55925b2a624c3cadc88ff2086243447c9205185a419c47e890511a62354488933d27623f8486f88d72c163434592949f16ee564c96f96412b7223f498789112bea23e499e93b127fe54c447f9043121a3b944828f031e7a3b945d08a8724a62c3c7c596c727e25aac92d9531261e56e447f9043121a23e49028c2d20ce244499e8f0325aa241446b960b1a1a396c8448cfb164a527cb0a8f3b1eca42c4b118cbd192a3722b20ca9f2c81415e82b8df51cf5415e48289031222235446989992a6237d4781890d25aa24142dd88fd20ae23e4a698911276256e498795f50cee3f849ff916922de4b94a608efb0cfe3d948c1956f11461a9475d8ef30b5a3f3448f87c70f79394e5af8a87161e2c94a4f8f8b11fa564c54392532d8e496c9f896ab2a9a56e447f960b1a1a3c0c9879043121a422467d8c951b91402e47e8f032016394a8ffc8c329a6415c2dd916925ca45bc361860723fd590675f96409e7b1fec79e92e4ac472444987827d2c4655ba72dc8ff1dca2414842890311fe23e47728911267a4ec4a98930f2b72241447e95f51332235c33b960b29d2396c923508591f642144884e5b91f2396c72e8e7b0c8e3dc2923d5311dca241447f8ba111fa2a1c5878b25293e2a745af92471f5223e447d940d2d265aac4cc87ed2b72235cb058f3116ee3e3c9298f8b2d8e4984931954d122237d4adc95311dca241446b88ff2c163434488933d27624c3c821890d11fa235446988f9240a3f8461690df25bd582e488930f297a582c6f252dfa61e54c448288ff2c2a3204913961325be5b9c9398f032b72410c486908919f6235cba48c9519394cf67819531261e56e447f9043121a422477289052c2a320467d8a87161e) (q (ReplayFast.packedGroup 6 0x244410e890b0eea1f3438792cd23c65b8484c95f121624c14377890d05de54ea990d3211e8a23fa990d0e511fe4c8448888f90cd213c4adc911312f623f48528dfd082a54fc9879159297a504491c85bb2e094566a9f89112b72444c47c84f121ca456420a88fd1ca223fc8d58f03211223e427890e51cbe396473088ff29d237ac68689112b72444c8cc8c8111fa4294616841522b212a4334953f228e15047e184572ba64a54a6095b9261e2444afa90e5214a23e425484f10cd208747818541261a1fb4b8c9607255a1f5c3e395210d0e1a04a258ebb1dcd451e72f8e59228e244420a8ba1150e494c5878f8b2d8e49847c494272d56419c987912b18865774b8b9273082632f47fd9545192a5ada990ce611cb2397c47c84f1264252046f54dfdab722444987890d06ee07a41ee8dfd2d6939467288e572529444e8898f4511fd444e77291129bd723e447d87ed1bd5444e47c953f122223fc8898a8724a62c3c7c596c724c2439447e90a5185a2e847c488f91cc2397c86d866909e23cec592949f261e23fcb0a8c812b72410c67d8f03121a4224b89960b1a1a408c95696d5153e4474b559067197a39648a3953f2256310caee971724e653fc9955113920616ec88956d5950e494cb639261185a2e847c488f909523bfca9f930f1222087489585412daa581ca1391972d564e4c833921b2ba250ea811cf03261e56e447f9043121a5c4c8448cfb2c2a32044888391164a3cec5439253161e3e2cb63926121ca23f48528c2d17423e2447c84f122b2398472f90db09523bfc334953f043a44ac986902311f62a7c94a8039223a1c7c62196ab0f7649acaee922d287641a49c98e329e7723f447f88f909e243948ac953f1e7655bca408f1923ed45663919158aadf439447c84f12a7e56e4987956f0f1a1e648e68f2b1df555be47c90e5095213c4334953f2b724c3c986902311f63bee94a8efb2add43968728f4511fd50ee65e943aa1cb244447e90e512163e8447f50e591fa24448728fa111fd439648888f92a7e23fc8728a87161e2c94a4f891111fe3204adc969d082632f420a8ba112f610442078ffb24a63e2cb6388fd11f213c4334953f261e08748958f032bde2a1c5878b25293e244447f95b92d3a104c65e841517423fec9298f8b2d8e498447e88f909e219a4a9f930f22563c0c8449205185a3e246fa837703d246ac78c92d3028204ec5bb94272a9e58d42e18fa32d5645c48338c951a1a41048c2886110b6310caee9717270e2a1c92996c7284e5aac987912b0d0e1a049d595932d6d4e1e47d8a9f2a8a5adc9c394032c5e5a1c89395a3193a546cb6d8f1b2d664a828c2cc2d150e2c3c592949f1f16494cb6394272d5649847c49067208223f448895b9261e087478c95f5197a23e427886692a7e44ac8c293ff1cf6544caf894c1295a52c462187ed04de23ecaa295e72d6d37d64888df5281a33ec5439253161e3e2cb6392612b722444b4e8415174248146168f891e064224592949f11fa4c3cafa8413197a3fec47c84f10cd254fc895954f29da5dd4a1385c52d56419c91394c325ca34349ff90a91886218442d8eb12bba5c5cb12930f225656e4488841517422a1c92996c7284e5aacaee971724c23e24833868727565b9cac996d0ac4b55149c396252d0e460a913ca8724a62c3c7c596c724c256e4488969d082a2e849028c2d1f1223e433484f12a7e53b4a1396ab20ce23fca0681bb007233ec78190890722104c65e8ffb11fa4c3c10e912b244e2a1c9298b0f1f165b1c93095b912225a7420a8ba1240a30b47c488f90cd213c4a9f94ed284e5aac83397750b86553ca068b25293e23f498795f522563c0c3f685210d0e1a0496a886110b65f6422b93b918864c0caee95932e2e469a913d5452ba2489cbcb90a91ee6310c9c396252d0e53fcb7394031e5e56949288dfb26cd5e5e67d89112b72104c65e8ffb082a54fc987912b2f2e3bec6218f97270e5c14b1296871a1a460aaf7c90d19fa0ddc0f483dd23563c64af792d3028237f45bb942724ce541cb1a90ff2bd65aac616951722e2419c64a8d0d18864104aee94ff2e2e4d4c987912b2b722444b4e841517422a1c9298b0f1f165b1ca1396ab2bba5c5c2098cbd24ce419c82094ff0b862ddc1ee8ffb11fa23e427886692a7e3c0c3f694ad2982115caaf854316be564c8288f5aa6a723ec54f954526a64e1cb439127193a546cb2a95fb28065a94ac595a32db6593a872c9030b76444a8c1d4ff24a14b567818e7b25aa460aa06ca8724a62c3c7c596c724c256e4488969d082a2e849028c2d1f122c94a4f88ff2a7e23e447d8a9d281a5b548728ed92a9a489c6fa95b912225a7420a88f92a7e23ec3f68cfb240a30b4781908911fa4c3cafa84f10cd244acaa7977529021a1c34085c51ee2469c97293ff1886218442d94a8a34f54fcadc8911082a23e4bba85c309e233ec9028c2d1e06422447e930f2bea44ac8c1886110b6310ca54d3872d0e4eacb73c911082632f4b73951b1ff649cca7f94a9234e3e448809275250240fc64a8c9cafb356e448884152a7e3c0c47c94c12f2e5f64a9087c71d7650ca8c1d5b91222105447e953f11f24ffc8c194c12f2e3aeca90569d91fa2444b4e890b1f4223fab4ec8fd12225a747d088fead3b56e498788ff20862434b4e891111fe) (ReplayFast.packedGroup 0 0x90122c624249908ee512094c8699088f921ca12a477f95b9261e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008804000000040000000000000000000004000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008804000000040000000000000000000004000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008804000000040000000000000000000004000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 86, 174, 206, 215, 219, 234] 0x40008804000000040000000000000000000004000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

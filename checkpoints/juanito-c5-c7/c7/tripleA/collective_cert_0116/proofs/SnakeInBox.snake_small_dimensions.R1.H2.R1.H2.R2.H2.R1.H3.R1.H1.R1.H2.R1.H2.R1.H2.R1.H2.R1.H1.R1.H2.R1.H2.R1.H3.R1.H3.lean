import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x790da1ac35061092)) (.fork (leaf 0x12e23c44887) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12b8a6)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc2d7e23c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x11a62d26e)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x19a31446885)) (.fork (leaf 0x1422644a819) (leaf 0x158900))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1318b2)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xd9dac356)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1306594b0)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c628c31823)) (.fork (leaf 0x1a626c4a893) (leaf 0x150870))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf85e93d0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd0d9a244)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x126645274)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb7567236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x10e615266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe35bf24e)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x1428d4)) (leaf 0x1fe3bc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 36 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19623c4688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xf45e1258)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc9d8c240)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11fe38270)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xb1d5c2b6)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x109e0c416)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde5b524c)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13f8ce)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19231c24847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12f8ae)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xd55a3344)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13c8c8)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xbcd722e2)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x113e2043e)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe8dca252)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x14c69128a)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x9a11406805)) (.fork (leaf 0x1922a444885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xc6585308)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11de34270)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1762744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x132834)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xdc5b124a)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13365f4bc)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xfa1b41e82d)) (.fork (leaf 0x16a2644a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x123816)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x128e4a492)) (leaf 0x1101ef)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11c808)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x146685286)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 6 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 34 4 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x720dc0c817)) (.fork (leaf 0x11318d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18220420821) (leaf 0x12d82a)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xcd593242)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12363f272)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb45612c0)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10c611266)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x13ae6e280)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ae2644b887) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1308b0)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd7da834e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10a175) (leaf 0x12de54278)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbfd7823a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11662526c)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xec5d1254)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x14a23442883) (leaf 0x14785e)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x10a20c02803)) (.fork (leaf 0x1922a444887) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf0dda256)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc458123c)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x11c63126e)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1722d4548a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b5))) (.fork (.fork (leaf 0xa213424811) (leaf 0x105e04262)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xdb5af24a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13165b4b4)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15229c14827)) (.fork (leaf 0x1a626c49883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xca15422805) (leaf 0x12e8ac)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd259d244)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb8d6a2d2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10f617268)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1288a0)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x143856)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 5 6 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1a624c29813)) (.fork (leaf 0x19a27446885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xf55e3258)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xcbd90240)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12163b272)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x11a804)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10ae0e41a)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xdf5b736c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13866927e)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1aa2d44e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xff5f725e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xd65a5348)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x12ce52278)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x11d88a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x114e22442)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xeadce252)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x11621441803) (leaf 0x1468dc)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 7 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 16 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xd212414809)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12c8a8)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11ee36270)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x119882)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x108e0a412)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1346614c0)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf21dc1c837)) (.fork (leaf 0x13a2644a885) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfc5f125c)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xd45a1340)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x129e4c496)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbbd70238)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x112e1e26a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe7dc8250)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x14968b288)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 37 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 10 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 28 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf21641c819)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf75e73cc)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcf597242)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x124e42274)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0xb65652c8)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10d613266)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12789e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13e6754e8)) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1021fc3c877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe260)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd8daa352)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12f65727a)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11e80c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11862926c)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xeddd4254)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x153ea053e)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(prev h 1 6 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 29 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 5 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13222443885) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf05d9256)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc3d8023c)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11b62f26e)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b22844c819) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x105603262)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12589a)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x7a0d416825)) (.fork (leaf 0x1a62cc4a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf8dea3d2)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd1d9c244)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x126e4648a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xb8569236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x134838)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 5 5 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2744688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xf4de2258)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xcad8e240)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x139842)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb2d5e2ba)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10a60d418)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdedb636a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e)) (leaf 0x1fa3ec768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x19a32c2684b)) (.fork (leaf 0x1aa2744a885) (leaf 0x15587a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xd5da4346)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12c651278)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xbdd742e6)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x114621440)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xe9dcc252)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x14d69328a)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 7 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb21240c809)) (.fork (leaf 0x1922a44c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf25dd3b8)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xc758730c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11e635270)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x2023f4788ed)) (.fork (leaf 0x1762744d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x108609264)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdcdb224a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x133e604be)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xf21d41c835)) (.fork (leaf 0x16a2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xfbdf025c)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd3da0246)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12964b494)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbad6e238)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13583a)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xe75c7250)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1448d8)) (leaf 0x2023c4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 18 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xc216410819)) (.fork (leaf 0x15e2444780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf6de625a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xce595242)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13a8c4)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xb55632c4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10ce12266)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe0dba372)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x13be70280)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xf21d434865)) (.fork (leaf 0x16e25c49817) (leaf 0x15787e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x101dfc260)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd85a9350)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13d84a)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xc0d7a2f2)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11762726c)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xecdd23a2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x15369f28e)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 11 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 29 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x5209404805)) (.fork (leaf 0x19226444885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf15db256)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc4d82302)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x1388c0)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1762744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106e06262)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdbdb024a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x13e8cc)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x152874))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0xfadee25c)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xd2d9e244)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x128649490)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb9d6c2d6)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x110619268)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x145683286)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(inc h 21 3 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1322540c815)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xf5de4258)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x121892)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12263d272)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xb3d60234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1338b6)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1408d0)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1021e430859)) (.fork (leaf 0x13225c49887) (leaf 0x15687c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1005f925e)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xd75a7248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12d653278)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xbed7623a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x115623444)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x12a824)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x12621441803) (leaf 0x15069928c)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 1 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 11 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13623c4688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf3de0258)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x120890)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11f637270)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb0d5a2b2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10960b414)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12681c)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x134e624c2)) (leaf 0x1141fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1021f42083d)) (.fork (leaf 0x1aa2744c895) (leaf 0x154878))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd4da2342)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12a64d498)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbc571238)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11361f43c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x129822)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x14585a)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [30, 32, 62, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 10 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x340580a012223044010) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf7de83ce)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x122894)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x125643274)) (leaf 0x3d83c0768ea1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x11b806)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10de14266)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe25bd24e)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x13f6774ec)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19231444885)) (.fork (leaf 0x1422644b819) (leaf 0x18c711620))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x103e00260)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd95ab354)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12fe584ae)) (leaf 0x3ec3f87c0f71e43986b076)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xc1d7c23c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x13783e)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xeedd63aa)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x1546a1540)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 4 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 11 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 36 4 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 46 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x18e25c47887) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xefdd8256)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xc357f2fc)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x11ae2e26e)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x16a2944a885)) (.fork (leaf 0x13225444819) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x104e02262)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x12581a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x130e5a27a)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x620b414825)) (.fork (leaf 0x1a625449883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf8dea25a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd159b244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x126e46274)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb7d68236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10e615428)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x141e7c284)) (leaf 0x1fe37c5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a23445885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf45e13c0)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xca58d240)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11fe3846e)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xb255d2b8)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10a60d264)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdedb624c)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x136e6627e)) (leaf 0x1fa3ec7a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xf21a42c849)) (.fork (leaf 0x16a2744a885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfddf425e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xd5da4246)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12be50278)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbd5732e4)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11462126a)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe95cb252)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14ce9228a)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x11e21c07807)) (.fork (leaf 0x15222442809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf1ddc3b6)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc6d8630a)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11de34466)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1328b4)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdc5b1360)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e6027c)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13a25449885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfb5ef3dc)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x123896)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12964b276)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x11c888)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x111e1c268)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe6dc6250)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x144858)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 6 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 5 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 15 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13225c0c817)) (.fork (leaf 0x11718d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xcdd94242)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13a844)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0xb4d622c2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10c611420)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13b66f280)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d638c35863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1015fb260)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd85a9248)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12de544a6)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc057923a)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x116e2626c)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xecdd2254)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x1478de)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 39 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3205404805)) (.fork (leaf 0x15226444885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf0dda3b2)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xc4581300)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1c220430851) (leaf 0x138840)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e23a4588a9)) (.fork (leaf 0x13a26c4988b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc214426811) (leaf 0x106605262)) (leaf 0x3b03e06c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdb5af35c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13e84c)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xf21a41c829)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfa5ed25c)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xd259d338)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x128649276)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb956b2d4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10fe18268)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe55c3250)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1438d6)) (leaf 0x2023fc788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 24 5 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x420740c815)) (.fork (leaf 0x13a2344280d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x18220420839) (leaf 0xf55e33c4)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x121812)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121e3c272)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11a884)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x133836)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xdfdb824c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x140850)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1b634c2d853)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xffdf825e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x124898)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12ce524a2)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xbe57523a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11562326a)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0xeb5cf252)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x14fe9828c)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 19 6 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 35 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x11e22c0780b)) (.fork (leaf 0x110189) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf35df258)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x120810)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11ee3646a)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb0559232)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10960b264)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x134e6227c)) (leaf 0x1121fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16a2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfc5f13e0)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd4da2246)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x12a64d276)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbbd702de)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11361f26a)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe7dc838e)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x149e8c288)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a22444788d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf7de825a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x122814)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x124e42482)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xb6d662ca)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf216424819) (leaf 0x10d613424)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe1dbc24e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x13ee764ea)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023fc4087f)) (.fork (leaf 0x13225c4a819) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1035ff260)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd95ab248)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12fe5827a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11e88c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x118e2a26c)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d5254)) (leaf 0x1181c5)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1546a128e)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 1 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 46 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1201c02803)) (.fork (leaf 0x19226444887) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf05d93b0)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc3d802fe)) (leaf 0x15229444829)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x11be3026e)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1722d44c895)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x105603404)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdadae24a)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13165b27a)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x720dc14827)) (.fork (leaf 0x1a626c4b893) (leaf 0x151872))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf95eb3d4)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd1d9c336)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13b846)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xb85692d0)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1348b8)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x142e7e284)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3205c0a813)) (.fork (leaf 0x13a24446885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xf4de23c2)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xcb58f240)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x120e3a272)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xb355f2bc)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10ae0e264)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xdf5b724c)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x137e6827e)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13a25442815) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfedf625e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd65a5246)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12c6514a0)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x11d80a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x114e2226a)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xea5cd252)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x14685c)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(prev h 19 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 10 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 35 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 45 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1322240c809)) (.fork (leaf 0x1922a444809) (leaf 0x14b866))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12c828)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xc7d8830e)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11e635468)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x119802)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x108e0a264)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdcdb2362)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13466127c)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xfa1d41e835)) (.fork (leaf 0x16a25449885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xfbdf03de)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xd45a1246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x129e4c276)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbb56f238)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1358ba)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xe75c738c)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x148e8a288)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 31 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x14226410819)) (.fork (leaf 0x15e23c4580f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf75e725a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xced96242)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xd219424829) (leaf 0x124641274)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb5d642c6)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10ce12422)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12781e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x13be704de)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1021f43c875)) (.fork (leaf 0x16e25c43817) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13d8ca)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc157b2f4)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x117e2826c)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xed5d3254)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x153ea028e)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 1 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11221404805)) (.fork (leaf 0x13222442809) (leaf 0x14a864))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf15db3b4)) (leaf 0x1ce31c43847))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc5d84306)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x11d633270)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2364688c9)) (.fork (leaf 0x13a26c4981b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x107607262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdbdb035e)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13365f27c)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x820f41882d)) (.fork (leaf 0x13a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x107147) (leaf 0xfadee3da)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd2d9e33a)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x128e4a276)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xba56d2d8)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a268)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe5dc4386)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x145e84286)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 18 5 (by decide))⟩,(up h 99 [115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 6 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 21 3 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x13a2540e815)) (.fork (leaf 0x10f18d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x18220420831) (leaf 0xf5de43c6)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xccd92242)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x122e3e272)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10be10266)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13a66d280)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2644b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213425845) (leaf 0x130830)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd7da8248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x12d6534a4)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xbf57723a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1368bc)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x1721e41c829) (leaf 0x12a8a4)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x14621441803) (leaf 0x150e9a28c)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 19 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 8 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 60, 92] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x12223c0880f)) (.fork (leaf 0x15623c4688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf3de03be)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc958b240)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11f63746c)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb155b2b4)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x109e0c264)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12689c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13f84e)) (leaf 0x1161fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xa213424845)) (.fork (leaf 0x16a2644a885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12f82e)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xd55a3246)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13c848)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x113e2026a)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1298a2)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1458da)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1422741081d)) (.fork (leaf 0x1a625c4a893) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf85e925a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd0599244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x125e44274)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x11b886)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10de14426)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe2dbe24e)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x142854)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x13a25446885)) (.fork (leaf 0x13225c44819) (leaf 0x158880))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x131832)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13065927a)) (leaf 0x1111f7)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xc257d23c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x119e2c26e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12b826)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x148860)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 5 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 36 5 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 30 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 47 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27644e38e051bfa25ec4b1896512a2251404e893a9bfb370c6fd8ded1be232746fa8deb13b238144ed89c31c0626bc4ca8dfd1202244c70089231266251a702c9c9138e20dc4b54e039392271c4ce883f133d38066f68df1193a37ac4e489c7132a265c4c1898512ee25846fe89011226248c4998943127624f406e849d0fb137f64c289831392271c47c88fb01be127c3ec4dfb9b8637ec4e24dc3936e370c4dc4dfb9bf637d46fc89b3136a26744cf8dfd128a259464d89951bff260c41e89849937326c4bd4dfd933e267449d882f127937e66fa8df9129537d66fa8deb126937d66fa8c9d124937d66f88df5122937ee6f68dfa9be337b46f889029bdb37b46f788ee9bdb37b46fb8de911b2236c46888d3118622bc454880f115537ee6fd8df11bea37e46f58c9d1336326c4bd8999130a260c4818915124a24d44a58965128a251c49d893d1266248c489890111f223ec07184a10fb1326e6fc8ded1bde37c46fa8c9d1bd6346c64d8df3129223644b188ef12fa240c4af8915128a249449a4df99bf237ac49b4df99bf232744934df99bea37e448b4df59be237d44834df19be237bc4784df19bda37c446f4ded9bee37b44624df7917a36f445f4df39be625aa6fdcdfb1bd632746fc8df51bde37c44bf898112d6346c4b18c9b129224dc4938917120e23c446e8df391a2205c4694c9b92d624ec416893c9a3725ac4a8883312a537ee6fd8df51bf237ac64e8def1bda259c4b4895112a6346c4788907122e249c49b8949129624ec49a8925122a240c4778c9b118a236404f88d0993722f464d88be9a3737c46f688dd11be234c4628d1b117d37ee6fd8deb193a37e46fa8def1be237b46f4894d129e24ec49b8927122e241448388f911e2237446f88d1118e003c45488ae9beb37bc6fa88f29bdf239c6df88e89bf737ac6fd89389bd724ac6e4892c9bf732746fd8928993b246c6e0891c9bf737e46fd89189bf337e46fa8909121623e447988e7193a23a26fdcdfb1bf224326fdcdfb1bd623da6fdcdfb1bde23926fdcdfb1be6233a6fdcdfb1bee22ea6fdcc931922229a6fccdeb1bea23d26f5cdef1bd6238a6f7cdf31bde23326f9cdf71be622e26fbcc91191e22926facdeb1be223826f5cdef1bd6232a6f7cdf31bde22da6f9cc8f191a228a6f8cdeb1bda23226f5cdef1bd622d26f7cc8d191622826f6cdeb1bd222ca6f5cc8b1912227a6f4cc89190e22726f2cde51895379e6248de58fe2311a6eccdd91661378e6ec8b2e9bc337645964ddf9bb22caa6eecdd91651376e5938dd98fce2c926ebc00910e6002a6eac00910e2002a6e9c00910de002a6e8c00510d6001a6e7c00510d2001a6e6c00510ce001a6e5c0091082002a6e4c0051052001a6e3c001104a000a6e2c0011046000a6e1c0011042000a6e0c001103e000a6dfc0011036000a6dec0011026000a6ddc7f30fd220126dcc7f10fce200a6dbc7e90fe620026dac7e70fe21ffa6d9c731001536c6397800a9b5f1cb40054dad8e56002a6d5c729001536a6393800a9b4f1c540054da58e26002a6d1c71100153686387800a9b3f1c340054d9d8e12002a6cdc70700153666382800a9b2f002c38180089b2b002c38080089b27002c37f80089b231a6c0034d8f8d32001a6c6c697000d362e34a80069b131a4c0034d878d22001a6c2c68f000d360e33b80069b0319d40034d7f8ce6001a6bec671000d35ee33780069af319b40034d778cd6001a6bac669000d35ce33380069ae3198c0034d6f8cc2001a6b6c65f000d35ae32e80069ad3001c32d80049acf001c32c80049acb001c32b80049ac7001c32a80049ac3001c32980049abf001c32880049abb18e40014d5b8c6e000a6acc6350005355e29780029aab14b40014d538a56000a6a8c5290005353e26f800a9a9b13740054d4b89b6002a6a4c4d90015351e26b800a9a8b13540054d4389a6002a6a0c4d1001534fe25d80029a7b12e40014d3b896e000a69cc44b000d34de22480069a6b111c0034d33888a001a698c443000d34be22080069a5b10fc0034d2b8876000a694c00308720002693c003086e0002692c003086a0002691c4210005348620f80029a3f10740014d1d8806000a68dc401000534661a280089a2f0d0c0044d1586820022689c33f0011344619e80089a1f0cac0044d0d86520022685c3270011342619280089a0f0c8c0044d05863e0022681c31d00113406004831b001533fe0048319001533f60048317001533ee0048315001533e60048313001533de165800499eb0b240024cf3858e0012678c2c5000933be161800499db0a940024ceb85460012674c2a10009339e14f800499cb0a6c0024ce385320012670c2970009337e14a800499bb0a4c0024cdb800a0a440034cd9800a0a3c0034cd7800a0a340034cd585060002669c2810001334613f8000999f09f40004ccd84f60002665c189000133260868008998f042c0044cc582120022661c107001133060828008997f040c0044cbd80e6001265dc071000932e60378004996f01b40024cb580d60012659c00100ce000a658c00100ca000a657c00100c6000a656c00100c2000a655c00100be000a654c00100ba000a653c00100b6000a652c0450001328e0218000994301040004c9f807e000264ec03d0001326e00f8000993300740004c978036) (ReplayFast.packedGroup 6 0x3ef609a81431b713eee320876e9f730f7c3fa4fb783ce1fd27dac08705393ece4ff84fd14013ec627c87fc9f5f00dc05e4eb39d661fd27d6cdef1c0d3eae3fa82b903c20e527d4c76d0fdd3e9e59985f716693e962f587d69ecf3d9c3f74fa388de11cc6db4fa18f8a1fe2754c1951d521f927a7c205041a3d3c3f24f9f8ed61fba7c1c7af0fed3e1e7c38f829f3b1ec43fb4f9b8faa3e6632386f29f2f1fb413b881104f13e562d985b90fc6065c3f04f9385ca0ba46da4f0989ce3c227c8cf59012e02fa7c7c13d026236e27accf49017a209c7ac4f8d8fea07bc2bf8f650fc23e2e1bb83909f13065c0d2856e9f0f086c2da87e29f0b086410f87e51f0716ec3f04f81811e01dc0634f7f8fca0f5c10a82329efb19f43418db69ef703647678db49ef31bdc6b986f29eef17042dc87e10262068476b4f75826e04ec3fd4f738fc23d1c0e68095026e1fea7b8c4570a8a15a27b7c02b00ee03027a8cf510ef61f827b6c7e1034a07327b5c6430c963da613987ec9ecf1db4448876a9ecb0ae43fa4f63828e36e27b0c4b30fb13d7e1598db49ebb1fd404b808f1b6a0d8415983949e1f3c3c3f04f5b80ee3d660418db49eaf3d5c1d787f89eaf1e243c987f707521f8a7aac7f70e661eca7a9c2750fd93d461bf87f49e9f131c3ec4f4d8fc23d1c2a381a50fc53d2e7928f151cf53d2605f880b01853d1e0e587e09e8b16e42d987e10fc606940e54f43872a21d41c84f418e4a3cfe1c887f49e7b1fb412182729e77102c2874f3986ca1fd279bc7f9042a0ddc73a4f358cfe19e46db4f338fb212c443f84ae9e6301f403a8db49e5f13942a185709e5b17243f04f2b85760b043f586470c313ca612987ea9e4f1f64258888509653c963a287411b753c8e37986f50d561b1c6db4f2183921f8278fc7e30fb212442578d210b553c7624484910ff93c6e3ec8ed91b6e12342584e8f89e23a3a78cc84f04653c5e3eb84290bd60fe278ac7490e8636ea789c7e1043e3c0a788c11f09d61f6a785c1191e153c3e29d87e29e1b05943ed4f0b8236047c3eb8f0988c6159a783c46309ce15ba782c2bf0fd53c0e0e387e09dff1f5c4088efe9e030ee43fb4eff802a1f5a77ec7d90d5e131c2554ef39de62f32778cef118353bee7798bce9df33bcc5e84ef79de2307277ac7d90d42124c2574ef39792373c5e54ef1982e375460c4eef9db236dc29f856e9d773aec5f04eed9d762f8a775cebb17c93ba65f882f117e53b9e2d685b30b6a1f843fc8377038d3b9675485331c313b8e3ec84ab095e35c46978db69dc31f6476c8db7091a12b276fc20b0fbd3b766e983209db71fbc32087390a661d9a76cc45508d236da76bc1cf0fc13b5635e86bb0fee0b7c3f64ed39b9a0d8414e4ed182ce1f6a767c49501b61f8a766c7e5098217a2765c1eb0fca16340f187de9d9318fc3794ec784ae1faa762c2b1055236d2761c4fd028a1f82760c4c10bd13afe6e9834f06413af634f86a91b6d3aee5ee8dd117bd3ae626685910bd13ade1b68eb58eea1f7a73cc51d1cf134461e38d1107953ace19d87250fb53ac63eb8081024e004273ece7d0372159a757c6c91b6d3ab635286b51b6d3aae3ed811102623862754c1930a6a1f6a753cd5d0ff93a963ef853b0ad9343e6878db89d4710a43194ea1805e104c3eb4e9f8fb63a7619c8e9b806e058a74cc7690fdd3a5e6bf8d2d1b6d3a566bf8db69d271b046db4e919c1639f40db85669d1f13ec6dd4e8d87fa1f5a745c6c10d421be2744c7ef0e46191c3b34e878056020405e4e858f661fda741c2b905821bd2740c3a30f261fe273fc17502f236e273ec11f0fb939ee1e687f89cf3148c0bb8dbb1baa36e273bc2af054e36d273ac3cb0ff139ce1a887dc9ce31f9407d85e89cdf17a43f24e6d990a3252735cc831929371e6e38ba89cd3371c5d34e679b8e2e92732cdc71745326e64d8a6c9cc7326c5354e61993629a272fcc9b14cd397664d8a649cb7326c5314dfb9bf627f26fecdfd13d139666fe89e69caf37f44f24e559bfa278a729cdfd13c1370e6e189c29ca3370c4e04e4f9b8626fa726cdc31379392e6e189ba9bf337e44d84e499bf226ba6facdf51325391e6fa89909be337c44ae4e459be2256a706ce0d1281390e706893e9bd737ac4984e419bd624ba64ecc9d124138fe64e891e9bdb37b44884e079c0e23fa71ece0711f937be6f788ec9c7737bc4754df79bee230a71ccdf7118137a66f488b09c6f37a44574e35990e226a719c7f30f2938c63f9877c9c5f1fcc3bb4e2d8fd2189a715c7f106dd38a63f3824c9c4f1fc40d44e258de61bd46b788931b6d388e3eb8011100e004a710c0190fad387e29d8e1d06ee1f8270ec53b0a8e386e0e687e09c3305b43ed4e178c761d2c3b74e158fc6124c3c785aa9c271fa43eb87ed048e17e2708c4f509fe36ea707c7eb0c86192c3f6823904a538263c387ae9b8f2e7c6e38ba09937297c6e28a609bf337d44cb8df9193537d66f88df51c1137e66fa8df912c937c67068df1128537d66f88df5128d383649d893d1c1701fc3ec8467010a1f5a704c96112ee25e468d895a9be337c46f589329be337c464e89229be337b46f889129bdb381c6f689009c0f23e447d8e019c021f6421587d700aa1f72700c0590fb937ee6fe8dfb13d537f64ee8dcb13bd37ee6fd8df91bea)) (q (ReplayFast.packedGroup 6 0x3bca82bcbbd20ad41665dd90589fe72ee47f94ddb961e376a82fd05f20914186830905aa0c7418c82e5075a0ea41c283bd0771fed41be8378ad920e541e655790789937326c8254e639cc641aa730ce6120d9397e72f907c9cbb397483f4ffb9ff6292c72d4e539396394a725c9a11c9537b66f68e0c9c7f38fc7214ded9bda37aa71fce3f1c8137b66f68c9c9c7f38fc4878e3d11aa38ea71cce391c6a22b27f5cf571fd5441e15b8f238d0e1faa79ccf390fed39b663e8e6d18f231dc63a8e6b190221ec63f5015a02a1f62777ceef0fbd40d641890349ebb20c47ae4e8b9d163c8a844c41521113ed66e68fb4a067116c8194f719ee21f7a882c04f0fb9440e2d987e49e133c243ef4f459f0e3d12783cf070fbd44060f987e49d733ae43f24e179c2e1fba87fce01085943f670487f69c1f191c70750fb9c1602227accf590fe9370e6e187d899e333c43ec4f439e861fd277fceff1c41344668887f8a1f3374416650f79bae0d1a87ac1f10fc543ce3b787eea1e316ac3f150ef84aa1faa876c38f0fe943ae25887d8a1d3004c3eb50e782d61f6a872c1690fb5438e0b187daa1c315f43f050df8ada1f7a86ec56b0fbd436e25687d8a1b31eac3fb50d79ba21a7286acdcb09c1434e6e4844ca1a3375438b50cf87921fe2866c3c50ff1432e30f87eaa193374c38550c78f5a1fda862c1bb0fbd38c681f8e309b83370403450c384661f92860c1870fb942fe28a87daa17b0e643fa50bb87261fd285cc3970fe942de28887daa16b145c3ed50b38a1e1f6a858c5130fb542be25787d8a15b12ac3ec50ab87fe1f5a854c5690fbd429e2b387dea14b03c43ec50a384ee1fb2850cdcd0539427e00b87d6a13b00443eb509b9b8210f284cc61d0fd5425e30c87eaa12b186c3f550118c2e1faa6d9cdb32021424e3ec86b12123131c2584e7982fe39e2847c19d0a961f826aacd55211b1d1c3fe508b805a02f2740cf571d021f8a844cea108223e043eb5087811e025c6da4f979b9a1992679c20f042a1f8c3c387f899df33bc6798f96a10b1fbc32387210ecd420e3fa83d51ea30ddc81650119b46404281fd03f1ea137166e2818aa10314ec7a64df79bee235a7fdcffb14e541fe7fd8a74a0fb3fec53b4ff99ff22b2a83dcff9159941e67fc8ac8a0ef2bbc579507595de2bd2839caef15e13fde7fb8b00a0e33fdc581506f9fee2bfa7f9cff317853fd67fa8bea9fe33fc46094fef9fde308a7f6cfed18553f1e7e38c509f9f3f3c62c4fe99fd231a2836cffb14f141ae7fd8a7aa0d33fe456750679ff22b42832cff915a5418e5778af6a0c32bbc57c505f95de2bea82ecff71609416e7fb8b06a0b33fcc5e250579fe62f1a82acff517d9414e7fa8beea0a33fc460a504f9fde3092826cfed1859412e7fd8a7ca0933fdc58450479fd231aa6fecdfd13f541167e38c52a0873f3c62d4dfb9bf62852820c7df203e159c2358db699cf33b467380c2a07f0de43fa503d86aa0d5c6dc503b9c02015c02787ed0fae17ac3568632a0730f9c1f187fca06f00dc01c8616a06b1f6c05281bd02d940ce7058463017a40c601587d6a0171f24805502f89ce1f5a816c3950fe940ae27684e51b753ace75987eea05301e405e50278fb614446a0850ea04b1fd40f4838ea04714cc28750218ece1fba80fc7df0ada34cc2b350078fb6139c803501d8d4e3e8a80dcda31b75406679984af0fae380480150179a7236da80ac6f7202712ac2578d8d1db140466a38dbaa01f1ce43f6500d9d1e15f2805c6c10ded40263fc83a10fc5401e3ed85871e75401629d856ea007190c7b582390fd9400624684931b6d3ffe27484e31e493ff61fd87d69c93085c2e887e09bf31fd40f38339071d38de0f387f49bd31fb41688f971c0b096413087fa99e333c467b80f09b8733bc67a80f09bdf3a243f54e0781ae36d2701cf930ff137ce6f989729bf737ec6fecdfd1c0637c47068deb193a37b47038def1bee235c4688dc313aa271c72280a512a1380e7018df51b86275470289729c07370c4eb8e5113aa380c4d54df39be6346c72289749be737cc6fb88d71bde381c6f68c9d1bd6383468d89569bef37dc6f48e351132225c71b88a9101222aa6e1cdc31bf2391c4c289831c92267441e899e9ff71f745378ea914e13fe65628ecb158d3fde7fb87e31ff21f941098afc9fef3fdc3fc85cf15f93fe67c38afc9fef3e1457e4ff3977e37345e04ff59fea1fb47f987f70d5a2fa27f9cff30fb22f9c1718be89feb3fcc3ec8be905c22f9a7f9cbe91daa2f9a7f8cc0f1ba630427f7cc210fde3acc60f4fed984e375c6144fe99fd21f8c7f687f718ce3a046324fed98ca319c7f48feb8f221f8a7f4cc671eae31927e3cc4d0fea3f1c3fb8eb7189d3f3e62a8c571f9e3d467a887f89f9f3f3c3fa4fe785ae0b647c14fe5828204e43fd4fe3966617b459a4fe1968e2d2430485ff0ff93f7e20487fc9fbb00ac0b14fdb812602543fd4fd980ee020c7c94fd580563f527ebcf8f1e193f560eb8f909eb30e6442c838e99d707b40158f4919d63d627e9cdd11b6d3f462a081a50fc13f3e62a837918ad3f362b787de9f9731dc63d4fc983b20ddc1cb4f0b82323c2c3ef4fc7989a3ce46274fc58fee1ae47c14fc38fea0ae40f683909f831fd40ec837b07253ebe03d81dd1f5d3efe099812f0ff5) (ReplayFast.packedGroup 6 0x8e40298eb0a31b1fbc31e86f71aba43ca8c5c7330e6a3a3a8c4cc9d208d461e8b38c9ca30b2ccc11d8b34a30728cc0bd8a30a3031fbc29b8649204145fe11c8053213934b63f0854d21c234b469a90eaa2fb3af47ce4fb189ee3ec28bdc4f709f23c72754cea90fb93db670e8f6d0fc545e610d8f6ca2ef04740878f8f22b23c328bac2371db945ce291851d1b753c46788812b0fbd457e859902722bd33b674986f89e8b3d347a28f850ff13f5e40681251fad32d665a8ced1b6945c61168e6ea2df1f648008f26a2db30e461b835b06b21fea8b5c8d10072234a8b4ca7f1fa22a028b3cc391e2a30da8b2ca01027e27fa872d0e3108e43927b1c119023e046c853845f0fad3a4e3638e929d873b0c7b15163815202e47a35161930a03544c14d339ae236dc6988d3321a9457e6ce8f249d2b34d474a515d9f1e3c0a855c7d71ffa2204855515b8a661f6a8acc337066236e28abcc390e9a30da7f2c2451db93efe7df8fe51b71455630285fd0ff9454e2368db6a2a32ddc3108b74a22b2d645aa9111222935566aa90f2a22b2db45b48b8316fe41fc83e8bb3176244547208c031c85453e1be8f3ea01316b42dc9008a28f451c3ed514d82e236e28a5c39d074a45263fc85b30fc5451e7c781d921cd45163ed90e5109638628a1c0310fad45061be902ca27f1fd4673913d855642ea89dc6f51afa389289cc2bd0fe944de5b18b7ca26b2d8c5bc4ded96722d2a71fce3f16a1377e59c8b509de73bcc6ef506fa0de377a6edcef31bb541e68378ddaa0f72a5c83d4eeb9dd641e27f6ca9720f13fee7fd8a849fdf3fbc51b504f943a28da778cfef14793fd650e8a3ca0e327cc5024e5393e6282a7e3cfc71ca5392e7258e52a0d741ac71fce3f20e23bce7798eed9dda3bae7758ff51de23bde77b8fef9fde395672a904ea02b3de480a4e559caa3fb47e3cdf31f8d37de6fb8deca22f37dc88b4df19bee37c288ccdf7223141ae6fb906a9c7f37dc71f50719bee41c2779cdf71de53bb66fb8eec9dd737dc7754ff59bee3fd2778cdf71de13bde6fb8ef69fdf37dc7f7504f9bee413a72acdf71ca93fb66fb8fec9f8f37dc7e34fad9bee3eb2822cdf7208937ce6fb8df2a23737dc88d4e459bee3912899c5d90bf544c636c868ca25f1b64327512d8eaa1d4a895c7550c5544a63aa8526a24f1d5421851258f021dfa891c7990f2d44863cc8628a23f1e64217511d85f6022a6fac35d049d37c66f88df4a23337c44c6511b9be2446a722ce452231445e72291169f5b3eb44c45045a08a26226f6cded1311446e7d6898ea23341144c751179bda263a6f9cded1be5411e8238c729bcb30fc6f24c9d987a3792828d0511869390e7218c34a0af415c64e4e0d9c1a327288ad05717f5444e7068bfa9b8f2e246e34e5b9712396a888cb871cb5443e5ae8b70a21b2d6c5b8510b96ba2dca6eccdd91689417e6ec8b42a097412c5a15065a0ca417a77dcefb20bd4176832905ca2133bec82e4e35951e2a9a826ca8f1551326e5238c9a9bf737ec5174e519bf628b2723ce471ca137d66fa904c9f5b3eb44b74ded9bda25ba822cded208938ee63a8c7a9c7322a471c4e3d915638e2821c8a9208537ae45590429fe33fc46195059a0b237aa64ed05917f9390682c8bf69fe73fcc5fa4deb9fe62fe26f6cded12ad37c66f68df09f5b37b47d6504798c6411a7f4cc611fd137966228de49bcf310c6f3505198124142721cc0720a1415e5db90569c1b2ed482b4dc7973a371a72dcb9b1b8d39a65cc8e68a0ff2e5c7344e67972a399a83ecb931ccd39965c88e64a0db2e3c732506ba0d62d3271fce3f167541ae71f8b369bb32c8c6ec504b964237626f1cb1f1bc541ce58e8de29bc32c6c6f04ff7963237826efcb171bbd377658a8ddea0e341c46ee4ddb9622377271fce3f1bb541c671f8b12a0bf2bb482f505d95d6417a830cae920c1416e5739060a0c72b94831504995c6418a83acae120e941de56f90749de73bcc83b506f95b641da71fce3f20dd3bce71f8adca0cb2b0c8324efb95824192833cabf20cd3be655e9066a0d32aec8344ebb957241a283dcab720f53fe655a907a9ddb3bb47fc507995623fe271fce3f20f13bb65598e3f9c7e2a52775ca991c7f38fc5414ff59c7e2a1a64dca5d1935398e52d8e62a0ab29647314e6194ae3982829ca551cc1397e5298e5e9cbb294472f4ef19de239727fdca4d1cb938fe71f8ffa9de3293c71fce3f14693bde51c8e3f9c7e286a7f7ca1f1c7f38fc501504f940e38fe71f89f09cab38fc4fa4e5993a6396272bc9d11cad3fb67f68e549ca7273472a4e3f9c7e394a7f6ce3f139d39464d68e50a09b26ac7284e4f9352393a726c9a71c9d3f1e7e38e4c9c97268c7264e3f9c7e392a7e3c9a51c7f38fc4c34df39c7e262a6f8cdf11be539167228df29c7f38fc4b6504592e238fe71f89549f5b38fc4ac4df79bee3eb2735cc7f1cd53f3e6408e6a9c73225c71c5043913238e26f2cde52085379e6f38fce9bcb37948224de79bce3f1a828d05120993fc67f88feca0a341448274ff19fe23fba828d0511ded3fc67f88ef0a0a330348284ff198163fc282bd05720a5416682c90549fe73fcc7fa5057a0ae3baa82cd0591dd93fce7f98ebaa0af415c5ed5059a0b22f627f9cff317ad415e82b8ef8a0b3416477d4ff39fe6))) (q (q (ReplayFast.packedGroup 6 0x38f63eb8e3d001a37aa957c9510122254a956ce5724f946b680891ad2557091c3eb52a19766415c72092a0a54b4a945a452a988ba36da953c7e101fe3dfa952c607168d4a8e72485df218546167c781991c35487690e91850fad4a866018e42a53f131c861529d940246844ff5031a062438a814c02b20514a6e1db8eb71f394a663438f3ea52f1ac426386f2a52b38b48908750a2d329fc54091690a8e1f8a949c54321bd4a4610a87c90ff14a3e5a48603168d3b0e76189fea51b49dc1b190d8a51316b42d99288a517192c3f752898ff2420c3f052878ff24a162dc87e0a5071f8c940c5ad0b6649fe3f083770ff1396622c87d89a6b42b469a8f6099373ab48574d0f9982343a835c02d1f213c063fb839d06923c02763c7f710a23c02906c7f7073a0d2c780516b8fee16b40fc87e2a4bb49748b5920ca22b45ac92e9114a3a749748b591d2a0b3497482c51e5a3ca3b1c8354eeda3ca3b1c7764ef79d8e479477b4e55a3ca3b1c72a4e519ca2326a6fbcec71bed445e76391169f5b3b1c7d650459d8e41126f9cec71be539167638e449de33b1c8f28ef09ca747947294fc79d8e3f1a6f8cdf11cb1446676391189c1b49747064ef3a3ca3b1c7794e3fa3ca3b1c71f5057a4ba415a828d16b20a141c68f290709c8745ac7214ff1a2d63fc2889d25d2225390692e8e409fe749747f94fef9d8e47947f74eeba3ca3b1c7754ddb9d8e47946ed527da3ca27da6c3d1e513f137f66fe8a12a01f0b5480782d905ae436269acd351b0e36da93dc7df0b0214ec78352798aa216a47ce4ec98d5a3b2293bc36d0fe93a763ed86791d3a1faa750cea100721f6a93acf850ff216e42d987e104361f8a939cf250fdd48f63f585eb247949c6750802b216d49be2e785b3218549b63ec900121d549ae3e387f8a35b1fac20891ac9a1f344c687526999da1fe28a6c1732299499e3f58e2121d200e42f69010a4cb043c08e8db8a4c741b47329261a40e44d292fc6a71c8f1e3c7c14dff8fb21ac48758dfb9d2a1be2847c19f211e1f8a728cdfd1ca2286450b8dfb13fe21245004df19d8e37c44cf899d1bfe391a903cb8b240e2e3292ecbd324ba1fac89c8bd4a4bb2f4c3438bd4a2d71fbc6188e73185d37f66fe91e593da47944f74ec791a63b1c3f5916b0fb6105c4684ec791a600ec4684dfb942237ea723d1191c8d46168c28ec70fd5496e87388191c3148568c192150fc5496606b84991b6a373c75e52579e4a3a62652c0950126421c6708ca4a4ab218c85c524f8336493a929cb33047e2cd2928c2bb21d9493e0478f46a237410c1f48e38a2eb048c19b91749c8b391468d911aa49b32dc7a3524b8fae492611c909ca48f384485f5245899a1bca739ce730e761fda921c9850932260a920ccd30ff534366868e1a9c933e14724523fa32a031c3f58ea10c8e404291ec411202148ee1bd8e1aa473045c91bc199218937e615d8df8a3f30cd48fc4e8d9a6e3a3291ac6f7111e1be2919d0a911124372918d0ad215e34bc6c68f34a45f40f473d522d8dee3de46c58ed8a33f1f8417a82f3233d48ae2e387e0a44f3a4c6768759244d48a67498ced244f35dc7d052258de63de46b59000a4471f7c76c8eef1ad6429a910d1af23f602346da520d97fe4832907c34f241d487e5a48861168d487659982471669486e2718fcca4130dec90451cf930a12544c15039a072473a90cca891535485e50091c313fd48565198e791461484e5f88bf324230bd41798db4a41f0ccc1b4812922e948368db9114a417254404c8952a4130cb485d51d5806a4752903cb7710ca2dd2902c6cf097a1bda901ce930ded480682183ed1c7147fe75990ba9d8f2ccc2f98b34a1931c742f890c8a1df43bc42f8ec69c1338243fb51fd9d263cd437d51fb96ee2dd4134825d0ff547e61978db8a3ef00dc8ed51f586fa3d1a8f9c71b0e3e36ea8f8ca011c2227fa8f7c247219547b65a4824b168d47168e287f6a3d741dc5d88ddd20fa2cf45c08b4f16c947a66d990f0a3cf410c1f78e38a3cb3c443ee51e399a21fea683cd071a2636e285ac7db216a42cc38f8e8ea16342d444590b0a3c32a6c8e551df8fde1f6c750902f21661fac7ff86471d3147762088ea10fd6476e15d80bca3b30b4416e8db4a3af13a42718dbaa3ab0a246e0502f8fb63a84016902f2165474e6c486c516ee2fc488a51d196ee099c5ba51cf89e6435278ed0870185352e6e88db49a8f351c6a58f1ca39b254423a8952a3973fe483b51c99b9640f28e0c4972381471e0c787dca38b1e1c7ce51c39c22375c76151c19ef6123c8dfcdcf1b6d3f760908fdca37b17bc7cb51bb806e3b1405e51b9809201343fd51b797e21b445f951b59e661f5a724ce490ff13f4e23c8fd31b69468628191a0a367326470c519da33a1fda8d8ceb321cd46be5bb826316e946b62f990109e3b43c486a84f31e3946ae3ac86e11f4146a622984651b6d469e1f583e507c242346dd51a58fda3814666885f1ea53a566c68e94a3472fc45f982e705d636d28acc03722b2438a8d0c5011b7533363f690a31ed208d47024ca59ea63da46528ccd0ff5467e6da908703363d1a8cec7871f39465e8cb87f69c0b02540498e05210d466e61c903d186d466623187d6a32f33cc7ce51958186205406351939a7243aa8c8c497091e36da8c7c7d7005a) (ReplayFast.packedGroup 6 0x3e6299bcdd723414cd67009334a4ef49dc3fb820b0fb949de93b87db03be4c8c2b0933725061fac9988ea904424ce63e98e6ea5070ae434392830fdd4cde08c87dca5071ac47cd53318fb60ce401b90e2a4ef1f6c0ef9277266240b43ee81f525054896754818f1cdd4cd676a80ef21594cc69989335264615942b087dd03fa082410581f51cde1fdc3f186b1212648942d092bd0ec61fba99ac7d50fdd4cce94090baa6630f7c1e987f922061f8c0fa87dca65f3f046dc4ebf8be63afa996cb61243e2d7a995cfeb1f054ca62d987e2a64f1fdc34f87851f054c963f787cf1d114c8e99187d904121f72991d32303fa1f72991c4c70fc94c862d985ad0ff23d443f0531f84161f7298ec7db081a103c3f5931b8672438a98cc7eb057642ea985c38d21c54bee1ba902c99cf339c155902ca2930e7c1d391489a17342c6618db8a62f00ac7d2cfa5206d32de0638ce9196d39ce73987ee9d8b3e047624de580563a848594d479a82351a7f3c3051fcd406680c87d89fe33fc46f24dfd9bfa28aa6c3cdfd145137c66f88d869f2f1acc17187f6a57f03ec3ec84c902021f928bbd1770fb549660689258a4631b6c9184fd79fae1f6a8acd1590fb5401680287de9e2f00ac78b5303a6061f6297cd2f90fb14b3696687dea4bf497c3fb5239a4721f7a817c037205d477620591dc9bf337e43fa51798af245e2951cecb2545496e92d87daa1cb43943ed51e7a3ce1f5a858d0b10fb53d3e1bd8db8a60f150c854530d8fda4c3435a93071e9e131c3fb87e50fde1f3c39c92bea4f31ce486c5307a60e1fb49868ecb0d6a21143ef84691e2249e43f2858b0b121f6c08d87d71e2e4c0c2fa820d01d203b43fb80bd0ee61a047cb52798d6a21143ef84691e22081410181f30fee3c9c3f18773215249e43e787eea60f1fb498688450fbe11a478890a70ee61fdc10681f90fc64c1c98688450fbe11a478890a70ee63d3c3fb530d908a1f7c78887ed261a115498b92fb1f9a15143f181f3098e1f9298bc8450fbe11546b39317040a08340fc87e50fc617748b752ff838a42ea98bc7f70d7221143ef93170fc607cc0fb87e5098e162498192fea62f1fdc35c88450fbe35a46b3848d0fea4c5c78d930b04061f5c3f2811b0b121f6a98bc7f70d723b2c0c184c709961f9498b92a2a61b060c3f6930d098e3d3c3f281f30fc61abc26584c726321fd43f281e9262e430a98cc4c71c921f9298bc7f707aa1fbc3fc87cf0e72382298acb490c1a2d1a96fcb6516ce4b7c5b053118fea076c1bb8f5d1e913f660ed8f50a3d716cc9734f179d4200dc78b87ea9ea31fd415c8f509d471ce43208ea29eff1f940ea8f7ea5831f8493ec37703b64c2272bd1191c9a395c93e87e1155a482c75d8df72092392c7fb8e5325822cfc51d8b531cba2da45448b85153641fc7fc91eb25414c3e3fb87390f8e3e0a6bfc7f507be07a496251079bae3a3a953cecb0b1216049534d75a12a35d480853099d6a40b2983cf270b2a3f32986c7ed261a1fdc98387eea61b4c343e787eea61b4c343ed93090fda1abc42287df0fde190c98393050dee1bf43fb820303e6441c39c93030fc61f5c9658e090fea36dc6bf87f91af235dc33d87eb261e00b47ec830303d202f2986c7ed0d5e21143ef811b0fae4c0c10681f704061fdc3f187e50fa64c343f74d7f8c7e3cd437e530d8fee1fb4357930b0e7216847c153098fda1abc42287df1d263abc98487f7261a36dc6be8d7f26221f6c08d87d726064c2c0fb82030fc61f943e987ef0e7216847c1531386720ad48765311a6121abc42287df0fde4c3e3fb87f90c861ce43e790d91f063de43fa87711fd60f4c98281f31e6e1f8c3f0878d0a7616048065305a60a1f92986d3090fee362c3f787390f9e4af2985c463085212d2984d3070fdd3abe3628eaea60f1abc42287df040a08343f287d526061f5c08d87db260b14cc2c48e6ea607118c980c42921594bfe3ed92fd82361f5a97dc7df08aa3f342a28d390fc607dc7934fe3a43a3f8c3f652f98982116c85652f78f1e3b6274dc7db02323a6a97ad1b921814bce75a83b31fd63a1275ad2771d694bc62d687e4a5df3fcc60252ed85721fd2975cfeb1f394ba62a18dba9ec71f6c0c78f6321c547268e48f14a5cf1fe47c28e74a5cb1f7402990c09fbb1f6c0ee8fdca5c729fc8478a8099d302f467480c6a2bb45743f052e19e8a437284fc80d213d4b2696487d8a5bf2d7c90f8deca49b0bb43fd4fe79fce0bf47f58e749c471f5c711909d21d200a464f87fa997732ec92652dd80ae1f7296dcbb125414b663518f82a5af368484b52d581a2381a969ce6925422ec4968d07d1cce481c5bd52cf86ee0e6a966c19b03a24312965c7f70d46391a964c83b21494b1e6e48db4a58b1fd415c90ec9d471fb42f58ea2996f32dc6da52c38d821b1c77052c19442288c50b916520e13a7674e87f49b3b36746a08dbaa57f08140fe87f721b21dcc3ef52bd8fee1ac47c152b58fb2131c95a52bba10e3b1405f4de9812a025c04780930fda47646f480511e7a421a75bceb721714ae635886f8a56f1ac43ec52b58d6242b2888d111170641fc5d98b7f20fa2ec482b8b7b20da2ebc82c9051180630145ff8ee91fe53ed61b582af05a6090c7da52b3930a260c8e78f7b0fc53b3e4c28ecf13054ac66008ff11875)) (q (ReplayFast.packedGroup 6 0x45a4728904ca75f45a454453ad9fc62cf29d5d019175d37f66fe8a429be337c450753a99bfa29129d3d16915154e968b48a8ca7473f8c59f53a19fc62d029cfd01917614e7680c8bb2a73737c45065399988246229cbcb69272b2d3c5c28e06a7273acc84b5255a4aa40b29c8cf1121bd3ffe4c291611ffd35f66c58d7ca71f1fdc32184cd26821ab49c54fe79fce40b29c6c11b21c54e2e37b8f791b1636da9c4d2811cfe1f8a9a0c7f70e724d029c3cb5922164d6a901c7cb24054d6e80c8b5916aa2dbc5c1907f1b8e4a8488a8bb1265a4d6a897d12f0e7d408e81187daa3ab03d48ea4fa797fe46dc969511b9ca237c46fe8fe324a645a45219055151a2a8c88c8e4d255a283c5128a3f20a62a2c54f906720b641cc5a08a09144228ec72e8a89153641a48248ff7167e477c71a905d20be443c3eb8df71c9641c48278ffb20f641dc6ee8b3d16aa2da45c28dc725a62d945a78ddf1fc241e488d8eec9d873b0c5004d87969e381e5b292d3a0324b4a931d13724c54b4e5c092d2a5b737c47288dfd22d23f8c80c8a4320aa2a34551904d20ba412c50c8a0f144a28fc8298a8b153e419c82d90731682443c7298a21147639745448a9b20d241247fb8b3f16b22db43ed92e320ee377459e8b5516d22e146e3910d169e481c5b292daa5c745a49714e399be637dc71c898513064acc65c8e070fb144366f88dfd1ca240647f191691c6a290c82a8a8d15464174825910d1432283c5128a3f20a62a2c54f906720b641cc5a08b5716da396c3ed8e53144228ec72e8a89153641a48248ff7167e2d4c5b48b8520fe4a845d8907d17022d945a78b3d1bba41dc971cff920f62aac7fd916520e2413a877d0ef0fd539466fe8a491ca137f66f88dfd141a4b8c3f08d87243b459450b52e39be237f45068d871f6628628b4d16925c61f7a7f1cfe30fd648747d387eca70b439475591f8a7071a1c81653818d8e38929bfc5b30fc94df6285803921c94dee3ee8f11109a4b926f8cdf124a7272495f89c6a43340643ef9169152228ec7308a8b153e3aec8248ff7167e445459e8ddd20ee413c7fc8e5f24313e9e7d392530fad4de60658db4a2ff45fc3eb53778b8e1f8a6becd7d1b6d4dd63fb878d1f054c869478fe10c4a36da992cbf11d5e2fca7ffc49b0fc5477e5ac8b6d16de2d7c90f8b52a2bf2a7c75d52b19c823fcc60192b0a2673aa474c4e138c5e43fc709913308653ea63428ec89bdf08343ee4fb59f6a1fb29b9c7f70fde190439c8fc526e643ca7b1c77109da43226bfc7ef0c824d9639c9020a6e73fac917d22f0ff134668518d1921814aae2f992aaa6cf07d43ef52db96fe2dec7348e6725b540665d6928b1755461619a87e1230a47e29b4d36903d21fd29b4d36920321fe437786eb196a1f729b4d36926ce1f7c07f8eb50fea0f7c9b98df926c94dce3ed85891c92430c42787dca6d34da480c93670fbe1b8c37780ff26e63ad43b887f51afe0f7c15c93591ec637bc3fc87df0fde191c3f583390fb63ea43af8f2522be477c8ed8fff254d3ea63f78fa90a6639248614def8fbe1fd43b887f91d5237bc3ed87ef264a3ea48ef915f1ffe1fac79291db254f42fc6a48fcc9ec74c2481f87a11f421d643f753738dd61bbc80c87f90fba32d610281f3238a1f8a9b4c7f7040a1f7280cd0190fee08143ee5371840a1fda9b7c33926c940663f783d726ce1f7c80c936f26e21fd415c80ff0c8e192c32187eb0fda0ce401b8df926ae4da47948eb506ee08d43f08cb526e63d8c3ee5019a6de063c3ee536f8fde4dbc32187ed0c8e1fac3ed937107ae4d9c07f90190fc24dcc75a92a70fc64c8472490c2a54f07cc3ee5373a6e61f8c10892a721854dce3ef853b1d4a437478884e71c161f5c3ee802d22fd4a9e2d687e303e61f7280cc3d70c8e1fac3fa82b90dde1bc43758f5124fa0edc94d87b921b23fac3ee8e731e6e07cc10182ff0fc6168480c536f909e1f729b8c7f505720f5c9b387df01fe1fbc323864b0c861fb49b493710fb64dbc95353718fd61fd419c803726ae3ca41bb82350fc2160c65a536f909e1f729b6c6011b754dae16990a0a6d30b3c17283109bdf3aa419c8deea6cf07f43ee5365a6c21fba9b1c5c70ff14d8632387eaa6bf1f84843915c9e233c443ee4daba1b236ac7ce535d8fca4bc42da8e1aa6b72d3c83e8b6b16fd491e92387daa6b33acc8764f058d0e3c128edce0b0906476a79cc7f70fa6436265ac0bd196a02fa75aceb51e714d5e3fa82bb26754d5610187dca6a7035c65b5351a05e02f28a1d14324954d3e32186f29e431f8476b885b1e414d362d687e2a6974afc07f8e6ea2e34afc7549170a4b71f6c7c7925a99a33344866531b8fb600c498d5349857240a29a3c02b01793ef607b8e70a66f4cdc7de534588c600ac3eb51999c02015c02987d923324ad2686cd0f1a194d0e1e987f89cb3380402b8e59215937665568df1141a37f45128a4520aa2a345518ef920b6394471a910920e637645a091191c9a4ab45048a211482414c5458a9f1d7641247fb8b3f16b2442c6fb8e4b20e23fd472e8a8915363fe483b8ddd167a2d545b78e5b1cad4d063e986ad1f054b3e15c92cea67f3b440de80c6a67b214c862533b8fea0ce479f4f97806e03028c4c7f91c76455c8c44ed59daa3e5c3ec53318d4e49b2941c7cf0d62) (ReplayFast.packedGroup 6 0x47bc8fb8b5f12d6482c88b8e4d255a28245108a4120a64e9c54f8ebb20c241cc9d0910f0fca3e1ca0787f907a62ffc62087f718be31b47e78fcb208e21e43ee87ef0fd6191c3b88d710ac63ad40f68f831fd650047378e351f3e408425f913f2176355c6d787191e0a0acc6dd86fb27ea4b546e58d8b1bee448c72585a50b3a4f148388ad51476413c8248e5d1ff63fdc9d78a9d20f63fb49d1907720f2477c6ee93ad16aa4f446ef8b69193a4b7c5c2919b1702047473492d1273a4e7c7208c03271e30047f993ab24c637b48f2928f23ce34cc015813f1da150067058ea90bc24c2ca00938aa82335eca0880bd21763a849c954119d520f4c5ff8c410fb645949058b5f0fd625ac50c838d05664b54a04937d1e561c643ae93c51872446c64e540f8fca1f742d981f70fc5448e2e98e3322461752a05d40b26aa1f92a06c0bd02ba42eaa05c5ad0fc607dc3ee54098fb6043c08e92152336500c64e540783ee1f72a02c7ed0e7240eaa01cb5f0fd625ac50c87db2416459488d530b8fb607b4657802b02364c2a8cac1d7232a023c8dd4ff18b721f929eed3dd1fe144f61be913ca803115c3eb53ff9f0e16cc7a381a30fc54ff65bf92a1a13e4a829fdce9324694fe60158de9018d4fde0128095018d3f4e22b901f1fba1f5a65bc1ed195e00ac1598cb6a0631f6c788888320614fae75e93eb1b6d4de68d7937923f54e069c086f4a55f25444a991cd255e3f4a9fad2131b924c929f7ce4b27dd470e1af91c2a7e72fc45f992130d8a1b246e4808f1b6e42046b890dea7db4fb483c53f19ff63fb29f7d07920e24fb69338fec9c9f4ab47268e4f133e388e8e78df69f4b07b46578fa50179427e83e939e993f392c83851f783da47da78ec1db1e3932be0f69346a3df1fd48f78e4923de3e1c3f24ed384863b4a6becf9d1afa1be2656c7d700a232b465780d3193e033c6da8243213e388a7aac78d1ea947be8f782030fb94fae3c28f9c99eb33d49f4ccbb1b694f869b78e3499bb42e466e8f3ea7334e643f751efa3de4f829f3c7e50faa4c128f7c20d0fb94f565c687ed1a0247448cd93d4a7c3221c3fb93e11d524ce2976d063278d4ce699c87e49bdf16cc3f253e1a7c21f943fb845f0fae37bc3f6805108a2382c3ee87ef0fa24bb497884cd0fc24c143ed811b03b2450c3f586470d0a1bd4712802b1af6438c84e8eb323dd4bb69f0910325d94f961a6834f228d3ae6519817714614bb63f287f70fde4bb42998eb8a5db1fe41e98def0fda0b54705845f27c21fbc3ee87d700a21f6c08d91430fd64bc432386850fc20ddc97693e31a220c0468c53e39d661f6c3f081d922861f5c9c2803923f205548088e1b048e332487452ed87a64bb49da4d198fba1fb41a68d18a7c31f8c0fb87dca7bf091484e4def9bde1fba9eecc0127563fca9e9d04f1bba3fec9d68fed16aa41e49e953db99c23ca29eccddd275a4f5e5aa93d0a7ab4d6c64e53d396de4f466ef8b6b25be46fe5c28dc725a53ffe4c192d51ffe46fa9e7cfff1b6d4f367f98b7b279741b49d553c9a0924f1e7fb93a2a78b28cc8b98a309b0f1fac5af8fe11b0d4ce62669338a7874eb49e0ce5d1bba4ebc8f053bf8fea0ddc0ec8eb6a70f1fd40f692c4a5b737cc96d52d5930a4b544c14eb98fca1f4c75c4d8796d2361a926c2ef24994b8e50c87db147639749d78a9b20d24b8c82490771fee37749d193ad270d4ef63fb86ad1e71325e3ed8c970fad4eee72e93aea77341dc7f1cff71bba4e8c7f14fd78fb607647eb53b79bee392a949c4e325254b6e72592da99ef33d467b92e6a76b0ddc0ec8f3ea76737749d653b1849236e264bc023228a325c7104fe3a75a4d6a787ccf304223c3a8b0ca91222e39349568df1144a4ea45048a211482398c9d28aa31ca23be4832904b0fc62b5c8b0918320b637dc8398e4b274241c48878fe29fcf3ffc4c14e779fea39749d78a9b1ff2418c7fb93a326b64eb46ee8cb9a0ee41d456a8fed2306499e8278ffa9efb2ddc9ad5169a66e43826f7cdef041a1f7271aceb3204137be6f782030fb937be6f780f91c69494e6bf87ea9c6b1fdc3f287d1110e38d42408e6e9c6b1f7422f87d7009e11443f28e350fc6494c6f7845b1c1614cc3ed811b22d242943fa87f70fca1f4497885330fb61f84754873925961f5c0ec931b0fd619047be92670d5a4362933d28107a63adc9848eb3055e499c65c8e771f2633dc8f551698fb61fdc39c87e50fa238d43f1925322d237bc76a900f1c123ad47f385ad0fc138d60fb87dc9bb3377c5b592df16fe4b445bd939f20da39049d58c031fe630049c74fe78fea0f4c1bb81d91fcd494e3fc925322061f8a929c1f70fb945a67c387e4a71f31047f84def9bde118422887f70f9e4e3c3f282030fb9486661c8c9c9fc73f8c90c5019a03245a49298fe31bb14b7e7f192dea55b494c9564e57a2d2494c7f190191cad4a8680c92a0a2234064888525da032497288ad0192229474e80c91d2a3cb45a49298fe323c93bb68b492531dd93bde9298ef69cab494c72a4ef1a4a63bc27e3d2531f8d392e9298e4aa0bf3f8c82f4ded9fc637b2706d0191c193bce8b492531de538fe8b492531c7d377e7f18ddea22740648894fefa4a63fba775d25322d23baa6edd16924a6376a825cfe320953fee8b48ffa9ca339448b48e34a09b)))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c96dc3f3278a30e482192db19393cae50c939b144a4ea482a93a51546394477c906520962d7c82d90732742443c3f591ef12d6445c72692ad141228845209053274e2a7c75d90491fee4e8c8ef8e5b07a62ffc62080571ce61fbc32387db1c163c141c6838b05660aac37d92d527ea37dc72590711fea39749d78a9b1ff241dc6ee93ad16aa2da45c2907f273a3cac6db8dc908ae34c46da87d71bd646bc08d8fe51cee376490a8dda9e573c145af87eb251e35ec5a78b6525a6327461c8c370eae0d5c1aa8f2b21964994750940b90fa4aac84e514d88aa11a4253938aa81b47140fb87e2a81f4d543ed87ef281e503470591ef23ee1fac323914d0ff20f4ca05940188aa11a425484a727163e72a05cfcf0fb61fbc3fb940b0fc2503ca00940d229a3f2c3fc8e0b23de47dc3f586470fc61ce43f687dd00ae29245c687330e6a2c2c0f693f722ca482c556899f27e63b543d2869f214a08246a180bd268e3a843eb888308ae41026a1ca19273628949d49055274a413456a910920962d7c8f7896b222e39349568a091442290482993a7154a3be482d90732742443c3f5820915222a7c75d90491fee4e8c8ef8e5b1ade0f4c5ff8c410fc61f6c0f68c6d0fee1fbc1c682b30556317c92c92d527ea411c6fb8e4b20e23fd472e93af15363fe483b8ddd275a2d545b48b851c0e154c81890f1031a06440c08d4326f228c48b392e31939381e5af87eb203e437c75e8543251e459c5a78e0719394fce3ed87ef0fee502ca079401281a45343fc83d31f9e3f2c70591ef23ee1fac3238ad50fc61ce43ee8a490e661cd47398b0b03da31b47ce878f27e602f49a38ea10fae220c22b846b1e6a36dc37d8d7b0412425c86f871925d14fce50c87db0fc245949cd8a25275241549d2904d155a44248258e0b23de47dc5af896b2416445c4cf8e4d255a28245108a4120a64e9c5528ef920b641cc9d0910f07a62ffc6208879171a1fb43f581ed0fde0e341c582b30556317c96a90471bee392c8388ff51cba4ebc5508ebb20923fdc9d191df1cb608245488a9b1ff241dc6ee93ad27e63c4444187d700563e047f28ed12426501a9f9ca910fc2437c2a185a722ce36ec5198c9d254a395c5f883c127e550360fb87dca29b1f942d987e2a803503c86c84a9133e3a146c28d6f1daa1f94a058aad0fc2382c8f787db23ee1fac0f68c6d0fee3f3c3f78647277a1fb496e92c90fc62b543c3878d0ff23f2c3ee8a490412500405e93471d421f5c44184572192410682090df1e6a150c6dd8dcf8e32180484b5401961628643ed9165273628949d491ef12d6482c88b8e4d255a28245108a411cc64e9482691092096382c8fb8b5f04122a445518ef920b641cc9d0910f20a64e9c54f8ebb20923fdc9d183d317fe31043f681ed071a0e2c15982ab18be4fd496a90471bee392c8388ff51cba4ebc54d8ff920ee37749d694011e22220c81887d7030a00ac7f28ed1280f4f547c754018b2e437aa07d40f04061f72a07c7e50fee317c8f7940b0fb6382c8fb87eb03da31b47e787ef0c8e503c3fc8fcb07a6411ca008e730e721e9c39987a1280e40cc7829296a80f1f947c387dd0fda46645c687f9188221e41e98a490fde382c8f787db23ee1fac3238b0b0aca2a443b885571ae2158c75a81ed0fc24fdc8b28aad16be2864a038e6f097e133c0fb87e315aa16bc6e7818d03224534a068093011e4e6c512896b2416445c4cf8e4d255a28245108a4120a64e9c54f8ebb20923fdc9d193a920aa4e945518e511df24194825906120e64e848878bff1e0a0acc15586fb27ea4b546fb8e4b20e23fd472e93af15363fe483b8ddd275a421c9108e0523b24844678911521f23274069916ca29b07b4063814f1dcd373e70591ef0fc21f743f681f7133e2e343fc88790fde1f6c8fb87eb0c8e07b49858dcf017a030c85d8033011e025c759832f066a05540ad91d91d32386c86090a5198e453465191f9207a3f6c68c8d1719a1373e3eb8457264a2ab45248a190fb61f848b2939b144a47bc4b5920b222e39349568a091442290482993a7153e3aec56a90491fee4e8c3f193a920aa4e945518e511df241948258b5f20c241cc9d0910f07a62ffc62087dd0fde1fac32381ed1e0a0e3415982ab0df64b5471c94091c96438c87390c120e23a8409f8ff51cba4ebc54d8ff920ee37749d68dcf1b6e3e7e6bd909721321c641f98dbb22e643526e7c7e31b1a474c8788c9d0a3a459aa03c99f10f20f4c52487dd0fde382c8f787db23ee1fac32387e50aca2a443b885571ae23ad40f68ea90bc2501c37b8f990fc62b547828dcf017a42ec6c6833502b643c471ace7921815006a0787f907a61fbc70591ef0fb647dc3f586471ae2500422a84a9094e4e2c95e54018fca3e1c3fb87dd1c1647bc3ed91f70fd61fbc323903b18be31b47e7940f1f96411c3fc88791492159454887711ae23ad40f6940b0fc24fdc4cf94011daa1a7c96490a50fc62b5465d8dcf1c6a3e7c89f90bb056633d46da8cf101a60334866835b06b20d541ab87fb24ca064401990e29b9f1f942d785b110f20f4c3f78e0b23de1f6c8fb87eb0c8e2c2c0f68ea90a72178498587d708ae4c946db8f351b9e504437a5401961615945488a190fb6502c3f09165273628949d48a4920aa4e945518e51155a3be4832904b1c16) (ReplayFast.packedGroup 6 0x4eb45aa8ddf16d22d945c28b8125a241fc9cf939d20ae3af4992928f27a239046f68c0324c64f7274dc7dd03ee1f8aa04c7dd03ee1f8a8bec7db1e1a438c08e8f8ea80350043fa501f8fee437c80f859722f950063ed9401006e50249aa80f7257e1f9407c87ef0fba3ef48b887f703da0aec19c8e9b20623f4c78690df1b0a381c39c87350e661d843ad8763250e1fb43f190ef25e2165c2a187e11f3a36ec09f8ebd0c1643446bb913a9c0f1f74742859703ee1f8a6c2d40926aa03dc95f87e501f21fbc3ee940122e21f6c0f683391d3640c486f80371e1a3f4c7de87f70c8e361439a87330ec21d6c94387e325e2165c2a187e11f3a36ec09f869f1d7a180479a913b21a136169aa87db01ee1f943ee917103da5004a0483391d3640c486f8e850b2e07dc3f15401a8124d5407c87ef0fd6191ca0091ef26aa03dc58592bf0fb61fbc3fb87e522e203e4a0487eb0fea361494387e325e22ab456a8a4914321f848b2939b144a4ea482a93a5209a44248258b5f133e25ac90591171c9a4ab45048a211482414c9d38aa51df2416c83993a1221e3ef43ad8c391882317c6368fcf22063f2c8238c9d0ff21ce45c687350c8e1f745ff80e10412260c5488df7153e392c75d907120923fd47fb8e5d27464ebc8ef8a9b1cb63fe483b8ddd275a2d545b48b8520fe381c19a9215209e415c7fd8fed20f24f445f88bf3264a1b246b68e249c0f1f6c3fa81ed0fee40c47e990df0b2e3e746b793251c0d4a1e0fb87dc9b0b1fbca0491ef26aa03e43f587f50fee03dc3f291710c8e3a143ee903b21b236149de92870ff23f3c7e58d6f133e1f6c5af8a491f0e2ffc5858c6d12d6286462f9047271e1f8c56a92f10b2e16842ce87e1155a2614519920b22ca44646fe8df72736393482a8e4b144a4ab49d28e5320e228fc5108ff5209e414c72e8ffb274e4ebc54e8aa5154241a47fc8ef920c2412483b90731fee37749d093a3275a08245c691df16aa2da45c2907f155a37f482a93a5209a4424825910f1cb61f6c3f091652416310443c87ed03da28647058a9121be415c788888320623cd499293e3066a4f529c7c1f70fb94a1e3ee910303ee1f8aa04d35523de03dc3f291710fb6382c75a87f503da502401b82bb06723e5c78690bb10f207149435409a6aa03a44cf87ef23de4d5407c87eb0c8e2d7c3ed87f70fea07b42b28a911ca2317c3b88d711d6a03dc95f87e514921f747c38fbd0a6214e48b88bff161631b47e7896b143203840fb89830fc62b5488c910325e216c49408e4d0ff23f2c3f08aad255a411c9059165221237c45048c411bee412c5128a211c964ea4520907120aa414c7fa93a5274e39745518a9f275e3be475d8a9b20b641247fc90731fee41dc9d093a31bba443c8ef93ad16aa2da45c28dc7281242ec1978335242a413c7fd8fed20f2377c96f8b811cd24e3c82b9341264a4f549328f8f22ba029470c540998821f6c0f6838d016e0acc87193f5023650229c7cc410aca2a446b88bff0f464e2c2ce8a3320ad391e3fb869f1c8d4d569aa87f4a0af4e749cd8a25147e414c9d38a9f1d7641247fb93a316aa2da422b8d31248637ac6ed91e51c7e4b7c89b92631702399c9d5939f20b2415c6019051271e32746008c371fe60ef45f8517f9c163c44441917ea6ab4d5450c87db281e1f942bf87e122ca47bc4b5920b222e382c0f68c5f1616157c54891f716be1fac63687f71f9e1fbc323940d1daa35bc254869f0d5a267c3f68e4d255a45343fc8fcb07a6411c6208bff21921cd43ee8a4900ae4b2485287e315aa41f405e93471d421f5c22b8ebd264a3cd494785dd27e61bd2864c7db0fde503c2ae87e50afe1f84a06914d0ff20f4c5ff8c4118be31b47e78fcb208e21e48f7896b2416445c254899f1c9a4ab43fb86ad0fda1a7c6b78ed51c1647dc3f5864703da4fdc8b28b0b0abe2a442ad8b5f14323a1496e92c9214a1f8c56a878d149241f405e934701863a8401987d708ae432475e93251e6a4a3c88685e70dea35ec84b90990e321d7496d510d8126310490591171c9a4ab45c686470fb607b49f08f67204242ec38c93c51b76372c8f38df31c96443464e8c3722da466c1ad80d31a06329283ed39b144a4ea48f7896b0fc2482c88b84a9133e39349568a091442290473193a5154639445568ef920ca412c82d90732742443c3568b8d20a64e9c54f8ebb20923fdc9d191df1cb60f4c5ff8c4110f21fb46b782b305564fd496a8df71c9641c47fa8e5d275e2a6c7fc90771bba4eb45aa8b69170a41f45b28b4f1bbe4a3c83c8ebd1fda115c6988ffb1bd63bda83ed07f273a4b4c5c08c9d20fa30dc9cf83bf1c8232ec6018db5271e46bc9e68c00a29b1fdc35687ed09523b5470587dd00ae4b24994540d8fde382c8f787db23ee1fac323940f0fca15fc3f0916524162ab462f8b0b0abe2a442ae81ed18da1fdc7e78f9d21b23fac73987390e6a1f7452487ed171a015ca0687f91f960f4c43c9047229a267c0fb87e315aa1e3c7958dcd08d635b43eb86fb195e00ac7c0930b023648441c6838b0556031c768933f23b236d40c88fe50126070c7c790a501a643341a98f729e5747bc4b591171c9a4ab41e98bff18821fbc70587db23ee1fac3238b5f03da3cac05e93471d421f5c22b93251e6a36dc37d928f27e735ec84b90990e32)) (q (ReplayFast.packedGroup 6 0x14cc7de93bd25261fb48178057017a33a406382bb0566023c3f58db5210a191c6788dc30e6a3c5474c4d7183b61fdc9aa85331f7a382c75a838b04124a4c05e902f1eaa47ca817cea10a66408c81790b709d21fac84286470e66406c74c540984121f7a98cceb30e424c62910d3550b1208243ef534f8d5a4d3a927d24f0fc149063fc9241079e1fd29d8c7f90486091467a93b0a4834d5492092bf01ee4f9c91087dca4831f8c3fc93551c16490478287f507aa47dc0f68879195e1f943f580bd0fae19e40b090bb0fba082475a87df0b12220c80f52418fee1f8c3fc93551c161fd41ea91f703da0f4c43c87e50fd614cc3908d7f210a191c3f68e730e6a1ccc94b8e990fba015c92087df0b123e1c2d687e1281236846dd8dcb2526138c2a18eb51ae21e9c3d086fb1af647a43eb8caf0056046c7c082ab05660e346da92111fca33c49d851e99c16115c8ee8db70a3236348f4505785563c72a04c7eb212e3a8420892fd2815490610487dca44308243ef4fffa4863ffa775c67b19d94ff635686432489397e3428f98a66f280499b89fea6ab4d543ef82090fb93efe5bb8b7523a209a412e8fbea1f3097c87c53818e323a62956c24327e9393672692aca313432c43e9096a2c346bc9ad4d2f97e22fcc99283c1077637348cf53dda42637349924f5396ca44429dec7f70e724ef29f8d3f127a13c5678a90cc999b46bc9af53b1a07a43329aac7ef25ba4d52650cb7716ea32847ed826b04da4ec484353b7a76e41c296ed2dd0f9e1fda96ec7f507b61f543f24da59b4a2d2274dca3b28034eec54d53f1a7e241e2957c95112a6026c9575355a6aa08343ee538d8fb600ac9c652ffa5fe0302786c7db1e1a210c76853558fde47bc3ed8e0b0fee4d5407b80f501e61f94a008ecb0afe1fd43f08e9b006e0aec0608097011e4b7439c87ed0fba46648ec8de8a5bb500476591ef26aa03dc3f287f51d360aec70587db006e03042bf87e10aba03cc07a90d9277a3b543f692dd0fba37a63f680950fea1f6c19c82bb006e37a40c688431da2071485d8d6f234a333411a8367050a3d4c9ee8f8e9adf0d3c1a68f8e9bd31fb404a87db006e3c348be8137069a46946668235050a3d4c9eec2650ff53a6e8f7935501ee1f943f787f71d361f7407c87390fda46645c68b5f0fd61f6ca00857f0fc245949058aad18be1fd42ae855f1d962ffc58580f301ea4afc6368fcf12d628647c393dd031a210c6208de91f3a35bc254899f1a5e02940158025029e1f5c8fd8f031dce115c43c932522c24622697d1ef26aa03dc58594010abe2a4450c87db0fca15fc3f09165273628949d487ef0fee3a6c5249055274a2a8c7288aad1df241948258b5f12d6482c88b855d257e03e407a80f31d961fd43f587dd0e721fb48cc8f8727ba06344218de91f3a12a44cf8e4d255a28245108a4120a64e9c54f8ebb20c241cc9d0910f0d3e35bc6208b8d0e6a191c62f8bff18da3f3c7058d2f1d7a4c9479a928f0dea4e045ab8d7b1f962db48238e5b1cbe2b548248ff727462d4c5b48b8520fe502c75987571da230e409d8c9d23f64ff2a05c7eb212e502c8654e5f83ee1f72697ca190fb61f848b2939b144a4ea45249055274a2a8c7288aad1df2419482591ef12d6482c88b8e4d255a28245108a4120a64e9c54f8ebb20c241cc9d0910f0fba1fb48cc8b8d1c16115c6978d310fae42744c28deb0486091477b8ef1242a397c7758ddb275e2a6c7fc906320ea3fdc6ee93a3275a477c5aa8b69170a41fc9ce922103ee4ca2910cb55171a1fb43f087f91f9621e49fa904727aa4f448ae8dd9012e48826f4c7390fda39cc8f78e0b1fd61e9491a8f990f6e362c7828f350ff2372422b88790fae00ac060909d012a025c6f4824323b209bc6da921121f243346569240a7bb47bc9aa80f7161650042af8a9114321f6c3f2857f0fc245949cd8a2527521fbc3fb8e9b149241549d28aa31ca22ab477c906520961f7407c87390fda46645c687330e6a39cc3f5864716be25ac905911718be1fd42ae854f0ab63b2c95f8c6d1f9e4f747ce84a90d3e50244cf85b31c9a1fe47e592ad20ae411c5048c4115aa288482d8a4120e6414c9d093a7221e2a7c75d90491fee4e8c8ef8e5b24c63a84052802b1dce1f5c0a4813f08ae430475e8f351f3e1bd2931c69f1ade1f745af87eb17fe1f6c70592631d7a4c9479a928f0dea2d4c6bd8b69170a41fc9508eb3212e432c955887d25fa4272950c7db1e1a438c8be8131023a47448cd8b7f25423272931c7dd0fb6115c69787d721e2046c93192e4a7bb47bc07b87e51f0e1fbc3ee80f90e721fb48cc8e730fc203cc07a92bf0fb6382c7f587a5246a3e643db8d8b1e0a3cd43fc845710f21f5c015811b25ca03049c2903501ce34640be8d1319a23dca74dd35501ee1f94a00855d01f22c2c63687f71d0a43649de8e9aa4c705fc9c2505783ee1f7274dc55f152228643ed857f0fc245949cd8a25275247bc4b5920b222e12a44cf8e4d255a28245108a411cc64e945518e51155a3be4832904b16be292482993a7153e3aec83090732742443c5c68d6f0fde1fac3238c5f17fe3f3c2ed8c4120423d9c38c871d0f6a1fe47e590471d3616942d093c515aa261451d90491bee39747fb8e4b275e4e8c8388a9b23be413c7fc8e5b1ff641dc7f68ddd20f2) (ReplayFast.packedGroup 6 0x1f748b682b9040637bc68692c10ff14cfe3ed85330fba080c99c50ef83b2077c877530b8fba05448fc817d21813cae9d28e0b23de220c65787d6a79b36848154ca58fba082486f50bd9d6a42f49844d039b9648ba8b6c3df07a64a8298dc7db02364c6a930c1f70fb942f642590bc9c7f480471f9260a5b71fd42c487db0b163b2c19c803721764fcc05f53a385764e8a84cc5890fb6162c765803727e63e5a995c3b1265547d63f081db23e9477670591dca62707b498952f383da40a2877d0ef0fc144367c387f5221a42e497983b71d0a1edc82ac7f920aa39d2886d28106ee1f8c3fc81fb0f6e3a127feceb521d9353e3eb86130c2a1c646dd902b2152353c7fe53f38b1215fc78681c50fc141f69df87f8a1933c4427390e2a0433aa4810514d898e1bf2a06d1bd1b6e503e8158dbb0a9242a28c4d1890fd54db69b68db6a60f40ac9838dbaa7c71f6c2c484e70822381a91ec7eb0e42015c02787ed247a1f5a9c7c7d10c8e4a5a712d28123d53f467e887e29adb028c0598f4ca2fb1f6c0eb917ca277220c86e50ef8a76437279dc7db0b223cea943d2f10fc1381e3ed8721204536168768d09205948f6320923ca6274c4c3fa52539d660ce49294fd39c86327294ad29520f140c66d0940aa20b41cc88252ab993a411c7e552a19bde1fe2735d2810fe94e669cc8e6a9f973f2c7354e3b9c7639aa7cfcc9f20fe3fda7e7c7ef0c8a14e481052959fda3f1c9334db1971a2e1472d911125a62ddc5f98d891b62348c94a874e9cd739ac96e8fcea4c728246f852fb85564bea721d1371c8546b68d687ec99cf1fd41558ce7205a03dc1be87e51ce216143f04ce799ce1fd28f4ca330a4228c2828cb6116b22db472d8b552426414278ac6e920414ac68a5914926bd32b688892df9bbe4b7a6a3c21d1e054f5668b922ea74f40f47b35051a3da414292cd25921e14e963ef82090fb94e8e7cd87eaa7431fac89c8f9aa7e3413c9f88c9ca73f4ecc56a90769d87285c3ed8a3b1fea4e5c7618c9ea73b4ecc67d53ad9d6643b2930cb6523ca2e0489b8e691c87399c7218c0320b24f2c9308e649e47096c8514ec99d921faa89cd1391e4541569088dc91d5d398e9ba8dbaa6d34da437e53ab96a62d3c5b48f52a0a336d49099160a49349243eb52d19d6a3acc85c51139c824f2c977d2ef222539b6736907925a138367069050a227444c8284e439c1a390a732ce6527554ea69d48e629bfb37f482a5071a75241526f8cdf1144d394e6f88a24a7374e6c5124e4b9c96394a7e3cfc720e13bce77993aca0df41bc9d64e699cd24e72733ce67273d378e6f193a09bc337849d14e639cc64e9282ad0552749398673093a6a0a7414c9d34de9906237a267dccfb27a935266a48d46a04f409c3f753eba7d61fda9c2c1d927094ffe9ff87e0995732ac6565185909646127ead2bf1fa934362d687e49b8f371c3ed513d83b644f29fec7d127f94ed69da87f4a5274a4c3ef53839d6a4e0a67cccf91a1946ee93b87f4a63b102c98e52318dba48c26ecd28b0c993fa6739873c9cfb3ad473e4e319c621f627b1c7351ec54df6754937ca4ab49543fa53599d6a4d62717ceb51c5d38ae75a8e2aa4f31fdc35c9278a72f28cc0bf8a30a3db1fac5b091ed272d41b654d8a2120d9481e54d92069bcf2db48ef8b60a02f3a546c6901721c14b4663892d11bce3fa296cc78525b137767e287eca0ff41fc9ce5073a0e64e829d7c6850d121fac72ec33921753fde8248ff727463fd472e93af15363fe483b8ddd275a2d54728910920962d648858e771bb2327483c8c39186e3fb43a48ffb278a413a903cff927a546fe5b291bea40348043eb4fd7a3a24d6a9c2ceab270a47e47eb4dc782424c6a95dc68509864a0a91dc7e11f1e48ec6dc504597e22fcc36986cd0ff9500651d940127a5354e36786cb1aa61ff29e7c98324864f3a68dcc9f209d3eb67d68d1b2089476e8ed93a0a3eb025c8fa519599b600dc8ca8075257546f633f91bc9cb7396c6e39207170545863f68b8d22c1446e7ff911aa5ff20ac97f4cdb99b2336c03e91baa39b47346db895108f2254a836ca3b27754b466ef92df16d62e045bd92d120da4e7c9d592b0a6a71efc37b53818fde191c9c04cc58fae1f6c0158cc4a2a711c48a94cc59da204f43f687db0fae01e401580511dfe3b4484e8cc5048609149fa93d51b7136ce64e9409a336372c8b351bd8d5246f2920d24123de1f7c0ff94089b07360c7d05105a21e39da9e9c7e315aa4f1483b93d2a3b7416c8395355846a1faa9e0d3ad14764f02a00d4011ff15026a04935524821f942c887ef099a14cc73750578c864e2a9f7cdf727dd490692081f70fb9335e66b9056a5bb4b743f752418fba080c3f192410b661f92718c81d21494906a04924103ee1f72892d1251c6140be5bb8e769ae33a849105409a5ba1fba920d2410fdd406e3c78f9ca49300b49245027a0423a6481390b71b521cd480d5221817a20c406252418ff249041e787f4a4831fe492087e507aa1fd2920c7dd24821f8c3fa87f910f20f549aa8533244239bc7c385ad094e1f840ed94091ae2082498c81db0fc61fdc2998fbd1c1640bc3b885630aae408c85f8ea123ba476c05e8ce9018e1f5c3f582b3011e44146bf90850c8e36d43f687a11d320b446d990a526a643c2817c1db0fee))) (q (q (ReplayFast.packedGroup 6 0x1f4499f93a51dba48943fa93fd07a64efc8b692f10fc207b4982926115aa1fac941899f1d6a21e432391ff16be0f3c6368c5f26fe3f2c823920b22ca16c473785390a6228645ff8c4124822c2c4b587730ee229245488fcd265240a485d8335281248548504edd8fea4ff443c933f03da3ad476e923c9f4b4e7491d51ff8fea07b415991ff1f494c5e8b68b0b14921f743e8931724c22b5298bd3a50a761f8490591650ee2150c8b385451432191c3fa83cf18da0f4c5ff8c4110f207b44b58c5f0ee63ad498b902921763acc19a8fa5242a446c6b65317a74a14ec3f0920b22ca150c8b38a190c8e0f3c63683d317fe310443c81ed071a0acc9c690e30fae02ac98b908122360f0c95550a1a236327281bc1f70fb93e960f690290fae01f47d280bd0fda40dc16e85f32141446e9fa911aa6531fac323899f274a1fd41e78c6d07a62ffc620916d161607b462f87730ee23ad452487dd071a0acc9c690e327ea3ffc3eb84e503ee459c56a93291f96411c64e931728064d343f05317a42a4f1438c9317206e3afc3f64edd8fea0aec72e523da74a1fd49df916d16164c8c5488a49267e16b43f0916512d6482c88b8e4f24c641c45518e51155a3be4832904b14124ff41e78c6d18be16cc7e59047098e267c1e98bff18821dcc3b887eb16be48f450c8a211482414c54f8ebb20c241cc8878edd0a8615142cb85990b2616548b3932526822b545198985193a2e348248a3b1bee40649e393bb193e4a945ac92069dbb48f43f586470bc24e9499187f527fa21e41e79241267e4efc0f68eb50fba1f449d78fcd1dba40a485d87d71d663c5474c93cd23113b769d287f5079e31b462f85b31f96411c2d68aad0fc216bc9918a91099e131c25f83d317fe31048b68b0b03da1dcc3b88eb514921f741c682b327ea3ffc76881f715a93b468b2896b2416445c727926320e22a8c77c8a09143228845209053153e3aec83090730fd6267c6fb8c9f1fea4eec54d8ff920c64f1c8ef8b5f19724ecc5aa8b69170a3944832904b221e396c9d291e9009e00ac03c938d018e3b440c8818d027a04c45c28ff527762a6c7fc9063278e32e49d98b55030a0604518904f1ff63fb483c93d125be32745c09167281239a42728edd1fca38845c58ca11fed47a63eb84e522ce3274a0191e91b0d48f63f586470bc216b47c393a526461fd49fe8879079e490499f81ed0ee23ad43ee87d1263248f476d8f151d321fb496b8fcd0a863d1470f8dbb02b2055c6d090bb01420534a0552d789c6141c96b8dbaa7fb4e943fa93bf22da2c2c99f81ed18be1dcc3b88eb514921f743e88209041a07dc5488c6d15aa4ff475485330a6214e499c92f126fe3e1c2d892810fc23f2c85e8eb724aa3d4482382b326de0cd43f58bff25064fd47ff8c411d06502490a899f193a500c01593851f02484468853398bc24ff26b6cc9d208e3f2c7928e9321e61e9c37d53fd8fba4efc1048a911ca207dc56a820d18da4e943fa916d16164cfc0f6896b18be1dcc3b88eb514921f447378def1a1a131c7c392811f961f84556899f217a3adc92a904722ca482c7a8910905660cd49298b5f222e393c5ff904b27ea3ffc6209409242a28249318df7193a37f451f8c9f1546414c5118ef9153e28ec82d8ebb277641cc8248a9b221e4f1c7fc9077276633ec8b0935ea77f4efc2d987f8a75f3c4408c8fcca77f4cfc3fa8eb5277e0f5443c92f10fc207649d787dd04124e943e8933f0fea4efc1e9887907aa4bc49fe87ed0fba015c6b69261267135b63fa87e103b23e1c2668eb50a8a387c7a28d6d015e02b485d8eb306724dbc0a5940b248a1bd46bd8ebca6734cfc9d287f526724efc1e988790fa20f5497884cd0fba4ff43f680570fc207647c3937f0a7214cc91291ef0ee61dc47e68f111d3e1fac3238f9b25761bd476a87a70d3e1e8c6aa848700724df498e91451d660e3419a87d7026235bc8798f8f00f24b9468b8e31213a032404b93b09aab07642d887dd01323a548a98ee721e235bc860852122e61c646aa53bf8fba080c266933f0fea1f743e892f126fe1f847c3928103b24efc85e936f066a44e415c80b5056602bc15586f3252e457476a8cf51a214ce63ee820326714cfe99f85b30ff14cfe99f87db0a664e943fa8eb50fba1f448b693051a1a131c94087e103b6491c98c8e0b2482158c673927d24aa408c40e82b30fd642246da8dc319e238928b6c2030fb9491e3ee924722da080c6f752478fb64e943fa8377267e3ad40ed93190a661dc43e883cf07aa3e1c98293231e2a491c27393510fae44e437680791ae2409a923cfcd248e387a78ac7d10e663c549ba53518fb614cc9d287f50ee21f7478884e709c61f5c027807920620aec9a850318fb614cc3e887eb0c8e421476d90271d321ccc3f68ea1206236ea8b6cfcb1492285c99f896b2416445c7278e5320e241343ed93a50fea0ddc75a81db263245b42998c5f0ee61dc43ee87d124fa3adc92a8209041a080c0fb913905661fac5af8a9118da2c2c6868ad5271e3ffc5519047155a44244cf8df71df2412c725905b144241cc520910f20a62a7c75d9049278e477c72d8e8909c64a9a744caad27ea3a248b3899f17fe1ccc6dd91f1254a327c5a98ff516d24eec5c28a9b1ff241dc9d98b4f16ca4b4c6208c9c99eb33d4718516d8fea) (ReplayFast.packedGroup 6 0x40c27a0c22b03b634343f0523f899a4cfc3ee87d1274a1fd4104820d03ee20749de87e3247e3d0497981ed0fae44ec2a185450a761f8480d833919b647dc01b8e0b01d602fc85390c9032206340c291a4a0373d543f586471ec6406c8de8dbb26da1c648c44e9183da47dc7488e9ea37b11ac8de501b8dce406c79a536da6da180475e536d9f3a36ac3c7936c9e8348fc3ee84cd03ee1f8c9d2933f040608243fa87d10fb614cc68687e12502076c7a08e6b0fae139c85391dd204539ae3ed87f50fc2076c7a08079017a3a8401687eb0c8e409a91fc7dd03ee1f8c3fa923f250239aa91fc7dd03ee16cc3f14e6b8fba07dc3f182031a1a1f8473587f5099a0aac1598839274a4cfc3ee820d277a1fb40fb87e30412131c7c3923f0fae44ec84080a119ee421a89dd33f274a44ec652523f805601e47c08cf71b6939ae3fa82bb0fd6133415582b3107244e49d2933f0fba08349de87ed03ee1f8c40e82030412131c3ed93e31a1a1c843eb8def0fc239ac03c8f8719ee421c91f9081272133de67b82d11c6148fe3f087d7210e36d47a3923f197a091c87450318fd61f6c3909293214e3c442749030a67f1f7499f81f70fc54efe0fb87dca50f44e4184934ea7fb04540968db8a67f1fd475a933f27fa1f6c94393bf06720aec99953bfa74a1f443fa933f27fa1f6c9438a191f0e45c462f87730ee23ad452487dd0fd62d7c9df924104620c3c5858e710b5e4dfc9788bff0a721fe47e585b125021f8455683cf22ca3104636939b208e41c48268e5f12d6482c88b8e4f141228845209053154a3be4832904b21ca44e433c90bb1d660cd4a049215193a28ec9dd8aa11d764184839910f1c7e15642a285970b32387c548932526822b547c78a9b0fda2e348248ff923a24ee271fcb5f149228643ed9165273641c4905896b222e393c5048a211482414c552904d1df2419482587dd274a1dc490a8a3b27762a8475d906120e6443c3b993cf1bee03d407987eb257e1fd49d78e3f206e00ac56a9145041203a48248a91133e4f1c54d8c9f23be3fe48278cb91cb63fec9d98fed16aa41e45b493d125be2e145f88bf317020bdc7348f751c8636fc7f08deca1cb1f4499f92bf274a1fac9df823125e21f8472f920b01ea03cc415896b26fe3f2c62f87f50ff20f3c636904718824ff43ed9165250216c47388539061e2ffc2d78b0b2482191c5af928714323e1c8b887730ee23ad452487dd271e4d3c7cd86f5133e2e3487290bb066a502490a8c9d1f5215642a285990b2a2a449928ebd15aa261494790189f532d7c5248a190fb61f848b2939b20e2482c4b591171c9e28245108a4120a62a948268aad1df2419482587dd274a1dc43fa8eb521760cd490a8a3b27762a8475d906120e6443ca048c9d1d661fb402b93af206e2b5482493c71f523dcc10493b3152247827d4c7eb0c8e1f6c3eb8e3f1af646227b9c7ed0fc21f6c3ee802b1d564e148a280c1069a33ec0de930b17e20bdc7b950e5a4824e941c680a7016e082487290811e223f3272fd3a50fea4efc3e8933f257e08c49bf87f925e21f84940830f2482191c9fe87db250e3e1c8b88eb50fba397c7d491631daa1e9c3f680bb01e603d40548547207642ec77393af1d660cd47c78d6f026243cc68c90c126160d5468b8cd11ee94efe32387d10fea4cfc9fe87db250e3e1c8b892bf0fba03e407b937f25e24a043f090bd1d6e4b449c180a7066a4d3c7cd8ee722ba1fb43d3814b1ade04c402b90f327aa4302943c1d904524a1a9fed33f0fa214cc7de533fa67e16cc3fc533fa67e1fd40f68eb527fa44e49df83391dbb3ff48b6c87921754efe9d287d10fea4efc8b685af267e07b49fe913920522c2c62f87711d6a1fac33c8edd24820f4c1e7887918822ffc63690bb1d660cd4a048e5d260a39bc978937f0a723e1c2d887e1155a3f2c8238c9d1c7e151c2a28e1f23ea3cd40aa8dd1262d38fe8b287dd274a1dc490a8773279e1fac3238a49206e2b541048b5f1bfa28649cd8a3f20a62a948268ef920ca412c4b591192416393c5048a2114764eec5508ebb20c241cc88787eb20924f1c8ef8e5b0fae2a447e68a9b1ff241dc9d98b5516d22e1471f899f0d62400425a83f707ea0fc421190951b0e4c948228d1d21a538fe9058a1916be25aca018e3f26494c5e79880bc9cbb4ff49d28771267e1fd40f691391d6a3b7443c90bb066a50241e78c6d188216bc62f8e5d0b664aaa72ed3a50fba4cfc76e92410fea4efc0f693fd227240a43eb88791d6a42ec9918e5d0dba2fcc5488771066a48541e98bff0ee61fac33c93cf22da2c2c263899f099e12fc52487dd0b5a1f84a0181f715a9397627381591f0e38747e64edda7fa1fac99f87f503da4a049c153fda67e1fd40f68eb527fa21e476e82bb1cb93b769d287f5277e45b45858a490fa23b749828a19267e4bc43f09165273641c44b5920b222e393c5048a211482414c552904d155a3be4832904b27fa0f3c6368c5f26fe3f2c8238f8707a64d3c5ff8c4110f249040f687731d6a1f743f58b5f0c8e4a0c8ff899f27ea3ffc6fb8c9f1fea4eec5508ebb20c241cc887820915222a6c98b8ff9023a043c9d790631972151c9e38fa4a62f1f749df93a50fea4ff41e98edd0fd608245489283133e2d7c8b687d10b6239bc29c8531260a4cfc91293170fba)) (q (ReplayFast.packedGroup 6 0x353c33c8b5f14321f6c8b2939b20e22a44551904d1df24194825905b20e6443c4b5920b222e393c5048a211482414c54f8ebb20924f1c8ef8e5b0c8e1a7c35886db1d7a50344cf8bf31ee248049528da11de23bdc5a9909527763fec5b483f715363fb483d8b85213641d49d991e8a21b4e9454893f91f023d042c48ecb0fba4e343eb93e924821f440fb87e31eaa176c98353e98fba080c58593a51e8215fc5568a490b1228643ed87e122ca4e6c8388a9115463be40fb8ad520b641cc3f5858b12d6482c88b87e31c9e28245108a4120a62a7c75d9049278e477c9fc8f81277a2e343f6864716be31b462f87f51d961f449f48191031a06046208a31250216cc51d8fc31e7e4a6466e87f91f964eec5ff8f9b271e1bd4155904715361aa44cf910d25aa3fe49fa87351bee41dc64f93b316aa2da45c2907f1fee2ddc5ba8d4704ba09a470280f31eea3c4a9f4d3a515224fe43ee81f70fc61fac7a087f50b123b2c87193e919ee02dc9408f3ea7d31f8c3fa9281253133de9d28f810fd63d042c48ecb0fba4ef43f690e303ee1f8c9d28f410fea16243ed857f1d961f747c392810b663f0c79f8cdd1f364e3c15580b11daa33dc9f48e309f033ad47a087f51d961f740fb87e31f0244e494090ba9f031f741018b0b274a3d042bf8aad1492162450c87db0fc245949cd907115463be40fb8ad520b641cc3f5858b12d6482c88b87e31c9e28245108a4120a62a7c75d9049278e477c3b987711d6a2d7c6368c5f0fea3b2c3e88f8119d21fb45c6933f061e03cc07a80e101d22ffc4c1899f1bee327c7fa93bb15363fe483b93b316aa2da45c2907f23fe063462085b325021fe47e590bb208e029c1598ee727ea04ec8fd8ff6a3ff1f8c3fa90e3016e4a0485d533f9f021f741018b0b274a3d042bf8aad1492162450c87db0fc245949cd907115463be40fb8ad520b641cc3f5858b12d6482c88b87e31c9e28245108a4120a62a7c75d9049278e477c3fa8eb5227a1dcc3b8864718be3b2c99f8191031a31042d992810ff23f2c8ff83d31a8e411c96a93f517fe4e3c5c18df7133e3e7a99fcf810fba20747a093a50afe1f843fa85891d964e3487193e50fae43042ed87dd03ee1f8c7a093a50aa21dc475a87eb0c8e1fd42c487db0b163b2c99f85b3250245cc3fc90bb23fe0f4c0588f9b271e3b543d192591c6133a639c86ad269e38249a14f818fba07dc3f18f410fea3b2c9408eb6a7f317747a053078fd63d8c98350298fda1f6c3eb802b00f240a49fc8f0d018e42747c08ce9056609c4122826f1b6a38c47c78cf1195643dc6698fda9a8f1f845ba91af1c0a3cc406393f7029e351c8fd4fbd90f21fe2983d307267f1fac32387d10e3246246d09380a0fb1ce435693e11c1241f27a0c7dd04121fd43ee87d1274a3d048b8933f1f7a490495f8231260a1f6c40e8d451cdd3ef67de87d1274a3d0495f80f7260a48fc0f680f501e620ac7c39171267e1f7410681f7103a039c9de87e325e24dfc94087e1192e3c4486f8e1d2102052c0538f3e992f3d540f68e9f0fd6191c64b88831ec6437c80f85431d3a36ec38c86012311325e3f681ed0fba1f5c64b802b271a45149c28eab1ade04dc68c8d112616478a840d28121013ef63ee87d1274a3d048b8933f257e03dc982923f103a3ef46a2c20d03ee4ef43f18d450fd948fe3e88f410fb614cc7de4f418fea1f7410487dd0fa23d049d2923f244a4cfc106820303ee20749de93051cde1f8c3f68d4524824e943e8933f247e1f747a09225041a207410193051cde07dc3f193bd0fda35148f78e0b23ee1fac32390a51f3a165c6528f2b22720ae437950a5a74a1f4499f923f0fba3d04912820d103a080c9828e6f03ee1f8c9de87ed1a8a47bc70591f70fd6191c97887e11eaa4a049bf8f8703da3b5434f86b119ee429466b8cb7197636d43eb82b32276220c22b8f63017a150c80f8f351b7600e46e74d459eaa07b49d290dd214e35142cb85451e223a147ce8ebd1d3e1cd43b187610d523a743f58dbb26da462486590970fae091c01c807921394d2632186f6a47f3d043ee87d1274a1f6c10193049e831f747a081f70fc53d063fa8f41247e133499f87dd0fa24e949a487d7206243bc7548e9104124e949208f2f0fba43742a2820d203543be9d287d10fba4cfc266923f1e824d243eb903124823cbc8778f8725424ef47aa87ed00ae46b493a833919b647dc7d780371d2201d486e80bf1e1a06440c685470a7647d43f091d91ade469293ad3a526921f5c91f9241267e3cbc3e892a10fba406c2a2820921b946b63e8913905761fac3238f631b764e0438c8da123114a861ed83cf254140c69d2924109ce40c29a4d3a51e8248fc920933f21de133426784c7097e29243ee87d1009e4bcc08d802b269201e489c82bb071a0e1c1c582b3055607dc5ff80c718be1fac96a8ad50c8e40c48d68f0d21c63aa4117927518822c2c2d78def1a1a1fe47e587e1155a0f3c0479087026231b49de92131b8633c482387ed219a35bc1048fe515224e9c39a8ed0a35b1fac3e885332632139c283909d1afe46b2818c209214d3d063fa87db247e490499f87dd274a3d043eb84e70412429a7a0d23f0fb614cc3e884cd1e8201e481880bd1d4200b43f586470e42409a818d139057601e43ee804f274a48fc920933f0412) (ReplayFast.packedGroup 6 0x3adc3b98eb50b663e6a8cad13923293e6e9d28f410afe1f842c587f5227a2ab4524858914321f6c8b2939b20e22a445518ef90fba3e0408e811b0fae3d8c90a8a3f20a62a7c75d906114764eec54d8ff920c6378c9ea8c6d1086482c62f896b1d961f443fc8fcb07aa0ddca0483d3208e2c2c85d8c4117fe4f1c89c9287056632748ef8f9b271e1fb45c68e3927ea3b544cf8c9f209e32e473b8ffb276647448d78fed16aa4f448be8f3120f202dc9648ad49d6f3d043fa8ecb25023ada9eac5dd1e813e063ee820d274a3d043fa85890fb63e04620833916be1fac19a832f26de3acc5248a190afe1f848b2939b20e22a44551904d155a3be4832858b12d6482c88b8c5f1d961f743e88c6d27aa3aa40c8818f031a0544810925303ee2c2c73987330e6a1fb45c687e315aa412c7c392810b66485402b8e4f1dce416c70d8f6d0ff23f2c51f8a09012a024c047809720e650248239053144247ec8ec910f193a2a7c51d8ebb2776412454d93c71ff2477c83b93b316aa2da48888b65169e2d1c9528dbb1b9647e471381ab1bea38a46678f22a7ab3e049d28f410fea4f541c2924115224fe46f493bd171a1fb43e885890fb61f7419c87eb103a0cd481b87e31eaa2d7c5248a190afe1f848b2939b20e22a8c8268aad1df2419456a905b20be162c4b5920b222e393c5048a211482414c54f8ebb2092378c8878c6d1882317c76585df1f0e176c2d98b0b27c21fe47e593c71ce61cd41e9904723be430490a940917fe28ec64e93bb15363fe483b93b316aa2da49838f9d1f361e3c33f8f35255a503c9528b4f16ca3e5a983d3a51e8215fc5568a490b1228643ed87e122ca4e6c8388a9115463be43fa8f810fba0ce43f5881d206e2b5482d858b12d6482c88b87e31c9e28245108a4120a62a7c75d90491bc6477c5af8b5516d22e14826906520be443c72d83d317fe1f449f087352482310434f86a9255a4c1c969867916ca50349528b4ea7ab4e947c08f410fea16243ed87dd103a40dc3f1857f0fa24f52956c7ed0fb61f5c0158079270a42749568cfaa7ab4dbc75987e11d963e1c2ed92810b664f8474c8e7321824f540988cc6a7ab0cd49ea91f89bd33d043ee8de918da080c2ed93a51e821fd42c487db06722d7c3ee87eb103a0cd481b8ad50afe2ab45248a190fc245949cd858b12d6482c88b87e31c9e28245108a4120a62a7c75d90490ee2485451d93bb15363fe483b8de116164ecc5aa8b69070a41c45518ef920b6378c8ef85510ee64134832905f221e31049b78c5f1d961f449f092531f0e16cc73987a10f4e1fb45c687f91f9643041e99409208e39e47bc8c9d21e24f3c8008df7133e327c8278ffb1fda41e496f8f97a22247448fc8f8f198f331c70d4de9a74a3d0481b87e30bb61fd42c487db06721fac76587d127c24a043d39309270646567b28f9a9f031f7410693a51e8215fc3f087f50b121f6c2c58ecb0fba3e0474f82bb006e06440c68f0d25fe3ad49de87ed00ae35bc66d82d105ba4654843882b01814bfe76593a50b121f6c2c580371e1a1fd415d857f0fc24bfc96d4cdb8fea0aec3ed8cdb105603cc6f48f9699b700dc66d91a5017d503e7b1940ea7d31d149c04f81a74a2a449fc8f81277a2e343f5864716be31b45248f410b1228643ed857f0fc245949cd9071154641345568ef920ca162c4b5920b222e317c3fa8ecb0fba1f4410181f716161f8c56a904b1c9e3d5482d8a0920e628848878a4120a62a7c75d9049278e477c72d93e9248244347548181188228c42d98a3b0ff23f2c9dd83d3208e2a6c5ff8ff920ee4ecc5aa8b69170a41fc81480e101d2260c4cf8df7193e413c7fd8fed20f24b7c5c092f30cfe33147b192d31f3a4e2ca078d97254a459c6f68fd2a5a73d8c33c869f0db650345f98d9725a6461a979d3a51e821fd41e98bff24821fac9fc857f0fc2162476593071f361aa4662502996be1f741018b0b03ee2b549d28f410afe2ab45488a490b1228643ed87e122ca4e6c2c5896b2416445c3f18e4f141228845209053153e3aec82493c7221a06045188a3b27762a6c7fc907727662d545b493e90fea1f449fc8ea90b661fe41e98bff18be31b47e5904725023e1c6208185031a0644920907115463be482d90730fd6477c82690652096443c7c08f55277a2e343f686471d9640a489c867f0cf242ec9798cc5279e3bc47b192351f3a353c7f5938b1d323724a078749254a30dc8668b4f193a484417c8b6519ca44449fb91faa05349043ee87ed00ae1fac9d28f410afe1f843fa85890b163b2c983938f205144369d28a9127f23e043f58f410b123b2c3ee938d0fae46f49de87ed00ae15fc3f087f527ca43049f4924103ee1f8c56a82031492443433c93cf0b662c2c3fa87f907a63682778c6790fae3d8c9cd907115222a8c8268ef920ca412c82d9073221e29048298a9f1d7641249e391df1cb61a7c35886db1d7a50344cf8bf32402365c9528ef11dee459c5a993bb1ff632745b48a9b1fda41ec5c2907520f24b4c9d992de9b432ffc62091391d9615fc3f087f50ff20ddc85d8c5f18da3f2c82387eb0b12162c9c687d71ec61f447aa8d4f237a1f6c87180330072439c3238aad1f0e176c2d885af1d32368491a8f9d1fd64e2c6e4940f0e92433490882f705f20d9c7ba817d228d36863f587d71ec6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fae02987d709823962727c84d21e94db676592518fea0ce492851898fd6191c8c45105a096441270fc53b0fc2085470f53bf8fea0ddc2bd8f5d1e05342e6858f46a50b076c942514f8fea0aac8a74f718a661f6c7c792651dc946f683e87f7041a1f726f0c2b90fe93c863f08db91f1e3c827b1c3391e1950163f582ad050e3e0611a8f289e43069c7904f4190ae43729dbd3b7209d4e261bd9388a0fb41f43f753df8fae04949ef4fe9a0fa1fba845c2bb21153b2689c82bb1d9144be6618f469bb337648978fe8a74b0b943fc5241a50239ea68dcff920f62ab47fd8fb31a353e2e0ed8f8aa437150c90d507d8fba08243ee820d0fba41f40fb87e2a0fb41f492093a51e8216243ed87dd1f02046c3eb87f5280a0ce43f58f63021e47e46eb936f1d663c443e88de1237a3dc48548543277e36ec56a936d1c9e462433c93ea9bc31f746f081f715a937869d287730b66393e9d28f410afe2ab4524858914321f6c3f09165273641c45488aa31df21f743fa8f81021e50148fc9397147e414c54f8ebb20c2162c4b5920b222e393c5048a2114764eec54d8ff920c6378c19c87eb20ee37848ef8b5f209a419482f910f20fa31b4620811b023a317c3fc8fcb23360f548238b0b193a4ecc5aa8b691f9e1fb45c6939d23a24c94888924324024a5496f4fcfa74a3d042bf8aad1492162450c87db0fc245949cd907115222a8c77c87dd0fea3e04087940523f24e5c51f9053153e3aec830858b12d6482c88b8e4f1412288451d93bb15363fe48318de306721fac83b8de123be2d7c83e87f907aa2c2c9d98b5516d22e14620811d2336317c6368fcb208e32741e98bff209a419482f910f1cb6490408d87d71ec6375c9b78eb31e221f4439c86ad2682494c7e790f30a62179c9a792351ef24e2c9e792011f8e413c7fd8fed20f24b7c9e88b8117e239a472186d31bda469c5a48611215541f63ee907d03ee1f8a83ecc6d274a3d042bf8aad1492162450c87db0fc245949cd907115222a8c77c87dd0fea3e04087940523f24e5c51f9053153e3aec830811b0fae0ce43f58f110b1625ac90591171c9e28245108a3b27762a6c7fc90631bc641f471c93bd237a3dc43f68b8d264a4efc56a90771bc216cc9d28f410fea1f742c487db1f02043ca0291f906722d7c5248a190afe1f848b2939b20e22a44551904d155a3be48329397147e414c54f8ebb20c2417c8878c4102b6047462f858b1d961f443fc8fcb2336411c64e91d104062c2c9d9935b17fe03e480780bf2442023c04b807d1e6203947c983ab21f138e683e8f410fea3b2c9409308a0fb31b49d28f410b121f6c3ee8f8102361f5c3fa940506721fac83e93bd237a4efc56a8e38a0fb31b49d28f410ee641f471c93bf15a938e69d28f410fea1f742c487db1f02043ca0291f90fda47445c6857f155a292450c87e122ca4e6c8388a9115463be49cb8a3f20a62a7c75d90610b1625ac90591171c9e28245108a3b27762a6c7fc90631bc60ce43f582ab02360acc71c8f6522724e3c4cf8c9f197237848ef904f1ff63fb45ff8b5f209a419482f910f1882317c8378b5516d22e1483f8cfb22ae46dc92e8c9d0406411c5858e6c99f71fe47e593f519f6411a83ecf65227215fc3f087f50b121f6c3e8907d0bce4d3aa02c7dd041a4e947a085890fb61f747c0811b0fae210c7888a49143215fc3f09165273641c45488aa3209a2ab477c90650b1625ac90591170fea3b2c3e88c6d280a1fac5b082bb006e4bfc786917d1d6a04dc9cb93bd147e1fb48298057277e35bc54f87e315aa3aec7278f7120b64124504905f1bc628848878a3b27762a6c7fc90771bc23adc920838121524f748e28ed523aa336a9eec7e10ff24e745f893dd0782023c7a6540598da4e947a085890fb61f747c0811b0fae04744218f11149228642bf87e122ca4e6c8388a91154641345568ef920ca162c4b5920b222e1fd47b19215147e414c54f8ebb20c2417ca0282bb006e4bfc90f917d1d6a4ef48de93bf0fc62b547278f71209228249928de314422d5c51d910b27762a6c7fc90771bc23adc2d9939d98be1fd43fc8fcb07a60f548238bff161631049ce4eb7a76a16cc3fc54058fba50140fb87e2a80b16cc5af8a49274a3d042c48a190fb615fc3f09165273641c45488aa3209a2ab477c90650fba3e0408e811b0fae3d8c90a8a3f20a62a7c75d906120be162c4b5920b222e393c5048a2114764eec54d8ff920c6378c88794051d6e46f47888f71264a4ef43e88f5527aa31b462f87f50ff23f2c8238f8d24820f541e990a9161631045ff8543278e36ec6ea9265277e4e7c67d4f8d8fba4e947a085890fb63e0408e811b0fae3d8ca04857f0fc21fd41bb8b5f149228648b2939b20e22a44551904d155a3be48329215147e414c54f8ebb20c2417c2c5896b2416445c7278a09144228ec9dd8a9b1ff2418c6f1910f264a191c76587d11f1a4ed466e929917fe1bd415591951ffe38e49c78ebd133e4a3c6bd8c9f16ae462465c8b6d0e32378472d8dbb18822d4c8f38c9d16d23bcc9ca54058c8e015ca024eb796be29249d28f410b1228643ed857f0fc245949cd907115222a8c8268aad1df241943ee8f81023a046c3eb8f63242a28fc8298a9f1d76418482f858b12d6482c88b8e4f1412288451d93bb15363fe48318de3221e) (ReplayFast.packedGroup 6 0x285c2c48591152607d44b58ad524164c646fb924f0fd60aec19990baa49f2ab44ce87d9239e44647268e5320e22a8c77c905b20e6392c5108a4120a62a7c75d9049278e379c3fc924f2426374c62087ef17fe48d47cc86470cf242146bf919f24623a6439987ed171a357494e920f193e2d7c7fa93bb15363fe483b93b316aa2da45c2907f1fef3fdc5bb8d231b1238b436a91210dad45d63f787f5251a4a1c19a87ed21760d3c8ba93a0a0a3414450c87db0fea4fbc8a192dd0bbe3eac8de87d9098e176c2d987f90fde4a047c39243251a3b2c9279213230a42ec78293a2a30b177c9f792dd0bb61fd47d591bd0fb2131c8a192430fc2482c765928d250216cc3fc83cf0fee4a1c5c687ed149226748e791191c9a394c8389165141228845209053154a41345568ef920ca3f2c62f8c6d208e31043f78f870fba2ffc585833926de4f8467f91850fd62d7c94b8f790e6a474434292ef281225ac9368c9d276e37dc2af9061193e4162943c7ef25ba1fd49439253217541463fa93ef22864b742ed85b30ff21fbc1e787f725024a34765931920a21fb49b2c64326c941463fa928d1f5646f43ec914327de4b742ef84c70bb616cc3fc83cf0fee2c2c52492430fc22ab43f78c411f96317c63690470b122a4c9408f871d961644927896b239e482c6fb90512126382c3ee8f330fae049c862908f03ea48e498c85af231e1fac91a8647210a4bbc74c87330e6a40f46ae8d0d1f3a3c7c8788e2f1cf21de489691290e9e365c2925051933a1f648e791191c9a392c6f890711546394477c906520961fdc5ff848d092616842cd85a31f3a4af45198ad51b321ce451f905b2812485c8299073193a327c54f8a231d7628ec82493bb278e2a6c5ac8ff9221641dc9d990511e6a3e628a1c7dd03ea1f8a977c67f1f313ed633f93739d3e1faa9f7c88d27dd4a5e83e92970fb14fbe9f787d50fdd4fbe9f787f704161f729f7c7e10fea3eac95b91bd0fb2131c765928d27de1fe41bb902d24aa3c143f58f990fdd4fbe2d987e303ea1f728a0c7f50556450295bd07d256d4ac67c3928125614bf621492fd0fb94f663ec8db70d4249b27e4cfc90fe94ede88c8e4d1ca628fc8298a09144228ec9dd8aa11d7641a45558a9d1ff6482c9db4f7d9ad2363c9928f7ca7db1f8c56b918327d94bae75a83b325d541d683c907527b14aa622792a89937326c3ec51eda22e39347298a3f20a62a7c75d9049278e28245108a3b27762a6c7fc907727662d546fe8aa31df2416c8398e5120ba412c5ac910b1bce396c8f693d125664fba998cd6126614b3696693731a21432e1e9937f0ff1326e8008c9a9ab7356c86553739f264dcc7da50599526441282fc53320bd44de84f9137279641648db92ee9f573eac3ee4ec1838a02fa7a3d07719722b5c7118c9ea6031f6435c930099ff4e5c75c91f89f573eac1e987f903ea16cc3f153c3a78e458639c916114924f0a7d5d28d03ea1f8c9408faaa61f4c3c3fb4ea38fda1ae4751539da73a42e2746ce8d1ec14e7643690ba9bbb39cc1a68ddca61f1ae498751138fda1ae48564e7b9a0e39ea8dacf7b2369468e5bf909f1cd23e9c5bd91a3222546e617791b8a5373e3c6878d171cf54a36946929b07a61fe43ee81f527394a6e94d87e303ea1f7294dceb506c61fdc83e87d90d623ce4739928d25ba4a6c263822719fe06bc0d987ef252a1fb43ee8f4725764fac3f590c11d523b042d087db1e66450a7a3ceb506c61fdc83e87d90d623ce494692dd0fde39cc2638cff035e21547a38ea90a661d8c8608e9f0dee4a5c70092310fd53d1e4b5928d044e2c2c75a83630fee41f43ec86b11e724b7494d87870ff21fbc3ee81f515aa06d45498cff146229246fe8aa3133a473c88c8e4d1b561cd494e9263147e414c54f906720b641cc728905d209628246208c6d18be3f2c82383692812327494a8b8d0fda39cc2638bff070206b40d7836b10aa490c7c385a10fc22ab47a38e1b249e3ccc9058ebb210e484c3eb918f1bee46bc9728b5f193e443c5118e77142e054c50c51f19c0243026b1c7d91ac6359c227926ca53b4a748f887e122ca1f6a80ec6b720394a3694687dd03ea16b43f1528d9f0e4a328dcc2ed23714bd697a87dca6bb07f43ee528da51a4a2c42a935d0ff21f841bb83630fee41f43ec836b0d62131c3e9929b1fd639d4180919f0ded4a360d6935d0ff21f841bb88551e8e0d8c3fb907d0fb20dac75a87ef0fa24a5435884c725364a343ee8feb1ce607d473a87e30b423ccc3eb8cef210d4d762d987e303ea1f7267fc7dd03ea1f8c2d983630fee41f43ec87dd03ea1f8c0fe81ad06d60da442a8eb50ff21fbc3e892950fda33fc1c083d30d624a6c9ae8d0d9fd641f43ec84c70d621f443fc8d0d1f0e16848668f33233e463c660535d87021f8c687935c99ff0da467f87dd035a21549a78d131b72477c7c38cf8a69f0d8c3fb87dd0fde1f440fa87e320fa1f64358929b1fd649067c39240998348d43f54cff9f0e33fc1b487dd1cfe1f8c66081ad10aa16b43f093891c354a563fb907d0fb21f4493c4ec1a0fa1f642c88ec0a48722347374de796b2379a9cec5b30fc5417e3e88e6e9fd31fdc7f487d920be16b43f181f30fb93f3e95a8d1f2125417e3ed85850a66131c73751df83fa07d468687e2a16b1f6c29985852169)) (q (ReplayFast.packedGroup 6 0x45949cd91bd133a162c4b5920b222e39345048a2114824ea45518ef9230628ec7308a9f1d7641848398a4927762a6c7fc9063278e379c19c8b5f0fb23d1c9d98b5516d22e1483f8e5120ca412c8878e5b0fda46646ab87331ce61fac8ca92b7098e3b2c2ae8773215a43ac7e78d3b0b463df43fc91b70f7e3c9491a8dcb06160c1c187932f2146474412f8b7f213e39047068c051fe64f2c5bd8b65169e3f8421387d71abb00ac7c84f7d9a76379c6ab8b8d1f0e4adc3e984c7155a1f041e985d317fe1bdc94b85d71efa357479a912b091e38b44c1936d16ee32b2955cc41273250243e092aaa32b4a1c3fb92b7237a1f6426387f5057646543f54e839d264532943cf870fea4a1c43b93ef0fbe16243ed8ecb1d063d3c3f5935725021f740fc87e29d071f543f74f4fa37a1f647a784c71d064bbc3f74e83a7de1f7c2bf87e10b121f6c3fa928706be3a0c7c78ecb10ee453c9af8f0506ee3e2c78980ab1e1a1f72782c7f90b661f8c0fc87dc9d074fbc3ef857f0fc21fd474183770ff23c143ee4e83a37a1f64263914b229e4d7c3fa928706c221dc7658f3f0fde191c74190550b661f8c0fc87dca6bf176c8de87d927de1f7c3fa928706c20d7c43b8eb50b121f6c2bf8ecb1d660e0c9b793e11d324d7c680914b245e16cc3f181f90fb94d7e3f787e10fbe3e3c8fc935f1eda386c6e59149215232fc6648f4b1c16118c9a287371dfe1fb28a7c5db27de1f7c3fa928706c20d7c43b85890fb615fc765914f1d660e0c9b793e11d321fbc6cd924323f24d7c6e591491e95490e3fa928706be21dc680914b245e16cc3f181f90fb9453e3ee93ef0fbe16243ed8c410fde177c585857f155a2a4450c87e122ca4e6c8de899d0b1625ac90591171c9a28245108a4127522a8c77c87d90fea4a1c1b08ecb10ee453c9598df7193e3fd47308a9f1d7641848398e5120ca412c52493bb15363fe483193c716b2442c65c93b31e9e2ffc1af8c5f24864adc3578c6f03f21f8c2d9928119f63cfc7c7915d01563c32921c7dd27de1f7c8de87d9098e1fd494388770b121f6c2bf87e1232a4ed492187f89dfb3de493652ef8d564bba9cbc1f90fb93d3e7a781f90fb93d3e94383b727de1f7c8de87d918de3d3c3f693970fae118c2148efca72f1fd494383611d964fbc3ef858b0afe1f842c487db05723dbc3f1887706be4e5c1c185b32562380c8f55397a7de1f7c2c487db0fea4a047e14f6f811e3dba7a7d3ef0fbe15fc2c487db0fc61fd4943887706c20d7c7658f4f272e3e1c2d992b123d64e949af53978fea4a1c43b93ef0fbe162c15c8ecb0b121f6c3ee85df16162b542bf8aad152228643f09165237a26744b5920b222e39345048a210fb21f8c8e78df7193e3fd452493bb15363fe483b93b306be4e5c8278ffb1fda41e496f939b1482398454f8ebb20924f1c5aa8ddf16d62e049d48aa31df2416c8398de7170a39a47a7933b16be131c6208e5120ca412c5ac910b1cb60d8462f8d0123a22dec7338f211dd20e748cd8e411d623f2c8238c9d222238345c68c050d5e3fcc9818e65226a479471e8f9325cd3ac62d987e2a0a31f6487586ab27b13c863f185b30ff13d3e3f192810fe93ae63fa832f06f63f0a9cbc7f519fe4e5c75c8f4f1f854a1e3ee93ef0fbe15fc3f087f51d964a1c3fc83cf06ee3c84816536d9bee327c52493ec9e0b07e42d987e29e433c843f791bd0fb24fbc3ef87f50572131c78285890fb64db43f59195271e4142943c5b303f21f8a828ced51d8d3c869f787df0b121f6c2bf8ecb1e4241443fc4f218fc21fd41e78377073e0e748a08fc9205a3d7419a832f05663c846da532f8fea47e499752438b6607e43f1505183f216cc3f153efa7de4adc3fb820b0fb9450e69d8d910b42448a9f7d3ef25ba1fd47d591bd0fb2131c9468ecb0fba176c8a185b325021fe41e787f720a2490c94387ed1b9a1f6426387f5251a0acc85d833926de1fac94b8f790dee48c49368e0110fe1f5c01582431d61490e8288dcd22864fbc96e85df0fea3eac8de87d9098e176c2d98fcb18be1fe41e78c6d208e31043f787f70b6216bc9409243155a1f844ce91cf2232393452487dd17fe4a345858ecb0fb6285c2c485911ca62a4c4b590711546482c98c82b31df237dc85d8e4b144229048298a9f1d76418483993650fda2e3476192351f32191c33c908524623a6493687330e6a357443f929d231e327c5af8ff503ea4eec56a8a9b20923fe49e38cb91bce4ecc5aa8b69170a41fc8e98c9d186e0ef45f88ff6a3a72e3488c8e4d1ca641c45518ef91bee392c5108a4120a62a7c75d906120e641249e38de716aa2da45c2907f1ca24194825910f1cb635743fc91d31b6e34c46f58ef71ff63fb483c93d125be2fc45c08e43077a37b49528db09d872ab44ce87d9239e44647268a171ca641c45518ef90fc2482c6fb8e4b144229048298a9f1d7641848398e5120ca412c62087ef079e4b745ff87eb16c20ccc8878ec327762a6c7fc9063278e379c72d918f1e66123424885a10b3640046978f9d257a28cc7bc8d990c7a1924a0487fd0b46327498a8ad51cad48de0899236a6cb4d943f75051a2864fbc96e85df0fea3eac8de87d9098e176c2d98fcb18be1fe41e78c6d208e1fbc3fb85b125023e1c92187e1239e29243ee928d16163b2c82891750fb6) (ReplayFast.packedGroup 6 0x43029f0c5db1f0e177c58593ef0fbe15fc5568a910b1228643ed87e122ca4e6c8de899d0b1625ac90591171c9a28245108a4127522a8c77c91831476398454f8ebb20c241cc94387f7256e1f4c3ec84c718da3944832904b18be1fd4765919527c24d043fc8fcb06ee4ed482390bb07a63ad49758c4117fe43647ce8dab252a39cc2d28a490fda2b5c9dd919920922a6c9e38ff916b23d1c88593b319c234fc5f986f7246a1d648f692189a7f2e342d287f90fc234fc6c591231c66349c6948d570f3a30e48958c9d1c5a2ddc9ad8bf124260bd47b74ce1a56e1f4c9758eb51f0e1f6426387df1b9a337c6708f6b0dee4a5c80a8f79271634fc6c58ed9224638cc8758fcf1a4a355c3ce879f1a72449c89890a921fe1a2c9c0902aa6834f848ca9183250e1fdc95b87d3237a1f642638c6d27de1f7c2c487db0afe1f848b2858b241628644b58aad1522267462f85df161646dc2d98ad726823ad47ce87b90f6e292479e8bff0dee48d494587eb273200dc9ed91ec9e7b177c58591bd0fb226749f78a910fbe15fc556858b12d6162450c87e124161f6c8b292870fee4adc9a08eb51492445c7268a091442460c51d93bb15363fe47a393b3273629047308a9f1d7616cc56b9049278e2d54a0292950fda46643e98f9d0f6e1e143dc90d90e6a39cc6d592eb1e7a4ea45518ef920c241cc728906520962d648858de71cb64f848ca85db1f0e131c6368c5f0fea3b2c79f92b319be33847b4830d2066353c87552b386fa28643ed9165273626744b5920b222e39345048a2114824ea45518ef9230628ec7308a9f1d7641848398ad720924f1c6f387d927762a6c7fc8f4727662d54a028b85171a1fb4728906520962d648858e5b256637dc64f93ed25be3dbc6da91af23464e627b7c7d903463dbc8da8e4e9e7f4a1c3fb93ef0fbe1fb48cc8b8d0fa64adc75a8f9d0f72436473985b31f0e31b42c487db0afe1f848b2858b241628644b58aad152246f44ce87d918be1fd42ef8b0b1d963cfc1858307061e3da49cc8d0519c238ac1b8911d199a2e0c9ff91a325be4fb464f8df71d9e421c78e8f4921f550165b58b69265a2d3a9ffc7e1011e4ffa666d1d11999353e3ed837d1a9e1fac01b8f0d280a06fc7bd8e4e9a9f1f6c3ef8647229a3cd42478e4f037e3c340158d4f1d314d0679e85bd0b7e16cc9f091950bb6460c94387f7256e1f4c9f787df0b121f6c2c5857f0fc246f43ec87f51d9642ec89e90ed26823fac3c187b721320c3c96d90330fd6191c7b3914d1d321cd43d08d4f00564fcc7a45099a7c246547c392870fee4adc3e991bd0fb2131c9f787df0b121f6c2bf87e10fea3b2c37b92352516190c3f587ed006e42647868f291c16338c0df823721d63dec9c490f4a6834a1c6368c5f232a3b2c87687f5217621e481f93ef0fbe16243ed857f0fc2162c2ef8b0b155a2a4450c9165273646f44ce896b2416445c7268a09144229049d48aa31df228ec7308a9f1d7641848398e5120ca412c56b9049278e2d648858de71cb61fdc95b87d30fb2131c7ce93411f4229242ae8773171a3a4c9dd90ad21d63f3c2478d371536260c7fc936d1e8e4ecc5aa92df1bbe2dac5c2907f1f4e4e6283fc5df16164fbc3ef857f155a2a442c48a190fb61f848b2939b237a26742c5896b2416445c7268a09144229049d48aa31df228ec7308a9f1d7641848399049278e379c3ec93bb15363fe47a393b316aa377c5b58b8520fe4b7c5c08e5120ca412c5ac910b1cb64a1c6368c5f061e4e6496d87eb16be44dc8f28ded1bd6109c7f04f3d8bbe2c2c9f787df0afe2ab4548858914321f6c3f09165273646f44ce858b12d6482c88b8e4d1412288452093a915463be48c18a3b1cc22a7c75d906120e63944832904b0b662b5c82493c716b2442c6f38e5b0b7a16fc8db93e1232a4a1c3fb92b70fa61f642638c6d18be1fd476587c10f7e1ed495e8f9d268239cc39a875914923ad42ae87731ffa1fb45c68f252732453437b93bb227a3f0485690eb1f9e46646e5830b060e0c3c54d8f6925b63fe43f58b5f1e8e19e49d98b5516d22e1483f8f3d1702427c7208e0d180a3fcc9e58b7b16ee47448d78d8f1b7236dc12092c69e7b2d9496f8b4f27da3f8464f84271bee1f5c79e92b2a7c346542ed85df16164fbc3ef857f155a2a442c48a190fb61f848b2939b237a26742c5896b2416445c7268a09144229049d48aa31df2460c51d8e61153e3aec8309073250e1fdc95b87d30fb2131c6368e5120ca412c62f87f51d660ce419a936f24a64f843f58b5f1d321fb45c68735221e355c52493bb15363fe48318f47278e4ecc6f38b551cb62da45c2907f255634ec1c1837706fa4a043fc91b70b7e1efc3da8f25246a3e746e5855d265e42b47e791d116fe427c7208e0d180a3fcc9e58b7b16ca4b7c5a793ed1fc2327c2138df70fae4acc121808326d534ee94387f70fa61fd49f787df0b121f6c2ed93e10e6a3acc9b78e99066a3e1c95b8d3b1d6a4bac1c48f9d1e961ed46814d3b9d66176c94387f70fa64fbc3ef85890fb61fd49b78e991aae4f8439991951f0e4adc8de87d9098e15fc765902d1a763e747f587b522861fe487583d3245934ee62f928718da1fd49f787df0b121f6c19a8eb30bb61fdc3e9936f1d324f8439a92ab24a62e342ef8b0b0afe2ab45488a190fc2))) (q (q (ReplayFast.packedGroup 6 0x468e8de91a3250e3b3491b87db03da1fbc78191a9250242e483e91bd0b661fe494085ad1f0e1f740f691ef250e130419a832f22ba34041a5914b2482341c96f90c11c024cd4856920d0f5244aa96fd3af029638728aec7e11ee202b48ae51a98fba07e43f14d75a37a41f43eb87eb08524c0c2f586411aea46a28d1c2050fb93c0676a8f00a46f46f43f784c1260a08143ee4d09a5121f8a781d1bd1d5208847665213a37a079415c92129a1744e475a903f205940268a5914920121f848438d0b1e0548be0ba922f1a1239fa967d1bd20fa1abc3219014a24f1f440fc87f69e1b1f6c8a28f0d065e49929f5d1bd1ace35a47774e8b8f963a2a92dd28d0735456683e899ca37b1f6483ed07d237a1fda8bbc03722ee456267ec02d018146f610391bd0fc945668ac8cfd24b541f63ee907d04061f9286ccfeb07423e0a904d2090fe937fe7d085451d253a3e3ac8fa09d4b160475251a1a3423a3c8a24e978fb24ae474b8dfea63f1ce43ec86b921d64c7c2d08fc4a32b29248294e639ea6398a8b3cc410fde365c9529167232949a60608835018d44ae95b912b0fa24a1c9348ecd09823e1c3e8907d03e607f410287e30fbe34946d590c70b5e16cc8f7914321d544ae3e8928724d23b342d681f30fc549a695b92870a661f6c7858ea90fa249a43f1912b252a43643f68e7327d64d02895c7d120fa44aa934c7d120fa49a4895cea9250e4c7c3ef91ef22564372934d269250e14cc3ed8f0b1d5213043e8907d252a349486c919d218e1fb473987630ff24fac860912723de168487551278982358c3ef81fd224e16843f090eb1c1611749c587f507a64a349679241246e468a934c5330fb607b43fa512ba3de4a1c89584c125f243ac70092691f3a43642d48e7325bd49a60fc85950fc53a362e387e29ddb28845118a191f66327a83ac545246748cc3ef4e559bfa44647268df71c9637c451f9053154a39545118a3b27762a84833905b20e6413482e904b209e3fec54e906920924f1c5ac910b1bce41b483a8e55209e3fec7f68eed1f662ab26f9cdf3193e413c7fd8fed1d19431e3fb90c7112a3e72812c7f503d2409485c913906ee49a28d1cd1323f14b7e860884d0fc53d0675a8f4099db36548754d27a03a349a9edce0b27b53f462a38fd0a3271f64263919319d949fe2db85bf24fd422e84587eaa7030aec9c052b3a2724aca9f6d07d0fb240cc89c92b29a9f4fbc3fc52b3a0fa1f6415d82b9271e1faa79fcc5d27314f6e84587d69b2b4c8c7e65361a6c21bea6c9cd931b2a4a72a02cb5528093cf60f487db031e3a7a9c0c6470fd535266a487e29d930ae476451318b661f929f4d3e90fdd4b6696c87f6a24f16b43f24f559eaa1fda995d2dd26553f9e6b08fe69a4b1fdc7f58f9ca77f1fdc35890d8a12341f43ec86b1212138ce75084189eaf1f8c7ab8e329fc7388c7f14f859f0a4efa6a9cd530ff135262778d48a497013c92552aba5561fba7b5c1f50fb937761a58ddca48316cc9205237a46e1f7a74dce9b0fad432e1ef90caa7d31f2c9f4521ba4361f7a7c5cf8b0fe94c4e98987f4a70b4e143ed5123a2461fda9ced39d0fe936760fc87e29c9f393c3f1533da67a1f7a89ed13d0fe93a1e7168e869f9f41f47e752b5a0fa4ad27f3cd651fcd368e6d18d9c9edf1fd415d9024a42703fc8194e2d83be1fd270bce170fd544ae78881b1214d355e0138095017d34a695f9139090a02f26f0cde10179349e23d847d21d54fc6199921518824fc26d2cda5237d3f9e7f393b50fb1448e3999122a20b418488251238f163e0a90cc1e90fe947b60f487f4a3df116c8f74d3f809e014c3ec92790fd94dee739873926f61fb28f7d1ef0fb13d4e39987351b75346e92a902d0fd61a1c941506d9c9641b468d505fa0be1f92925ce0100a6326c3f654098fa21fba9efc7df02aa4d1470e90dc99c3118c3ef52eb80723acc28690e2a52f1f4c94b4e8da0f2376c8e78ad6a3531a943eb8ead23523a327ebc7ed171a3f5a77bc96b24163bdaa00cad50fc64f146fe8aa31df2416c8398e512212412c5ac910b0fb628648b28a21193e50028cbc7f70d62465a9dac9852322260a8cad1bf19394a1e94387dc9d37090c041909c9c47445c7268a09144228ec7fa9183193e388c3f15063a092418c56a8ff923063a6a8dfcb57169e2db48df4fe3a736445c7268a09144229049d48aa31df2398454f8ebb20c241cc9dd8a9b1ff2418c7a38fe29b8300cc07e8191009a0a2c6e053e18fb6009409d8f0c9d971fb41698287046a3da29f7c2b907a649f2943d28718da1fdc2ef8b0b27de2a443ef858914321f6c2bf87e122ca4e6c8de899d0b1625ac90591171c9a28245108a4127522a8c7288aad1df2419482587d918be3b2c26387d3256e4f843f18ad5239e416c6fb9073193e3fd47308a9f1d7641249e38b591bce442c8ca87ef18824ed43fc8fcb208e4bac86c8f9d252a1cd43c78a490fda2e349dd919915363fe47a393b316aa50146708e0b08c64d1476c87d727be030408d94092496427464e87eb16be090c9479087169e46bc7a94ce1a37a1f649f787df0afe16243f087db250e1fdc95b84c70fa64f848ca87e3276a1fe49758f9d0b4243aa975c7f506ee3b2c75a855d0ee649f485d83d326de3bf29dac5b30fc546568ca87eea7c34f843f75341909a) (ReplayFast.packedGroup 6 0x47e40fe8edf246e432c89887e10ff23e1c94092cca6cf1f7493b93670fc6432c93b87df0fb63dac3f093670fc60ae4716912b015a4a04773815524b544ae8de907d250e3c0c93b87df0fde1f6c9b387e3023238b426090e3228a0cd409d8f8f026e44ac8988f8725021fe4688929b263e0bbc17687ed1ade4bd2895c1fd0fbd3dae3ef8f6b0fc607f497852378fbe0464716933d03fa4bc43f15277a37a13043f79277260a1f7491b87f722561fd475a92b324324a240f987e29a2f1f7486093411a2e343c92087e2a4ef46f43f787db250e47bc89587f524ee34247e692971d6a0ae40f68fc1205a4a043f192b70a723eec76652b7a0fa46f426091ef256e43ac97c8d1f246e1fdc89587f50fb607b43f7928724ee34247e6929705723ad47e0902d24fe49443f59359270e1dcc3b88f8726363ddc3f6873924a619047e28d5121e63fac6d78d910f6a450c7d1853d090e36ec203908c9eef41f48de84c123de4adc87592f91a3e380491b87f722561f6c3fa81ed1d6a1fbc94392771a123f3494b82b91f8236143ee9387066a40b494087e31cfe49fc92887eb26b21dcc3b8931b1e063eec7bb8ecd090e354420684070fae384c3fe811b25ca18ec7398d5b21e54ade91b92b70fed3dde3fa81ed1fa23e1c9438f03106615d47bb8ed7029643027e0d2370fee4adc8de907d246e1fdc89587f50fde1f6c94391ef24ee34247e6929707a61fe42dc87e10982432c3f181ed0fba3e1c98d8f0325f238047e08eb306720e143f58f451eda20cc0a58487268210349c287d69f8341f48de92370fee44ac3b987f50fde1f6c94391ef24ee34247e6929707a61fe426090eb1a724be468f8e0107be432c3ee87e30b721f842df8ecd0a7235440f682b91fa23ad47c3931b1e064e347e087d726021fb49f2934124ca05e487a8e83237943d683e91bd0fee4c043f187ef0eca1d8c7c1932b1b2243d48a991c10ffa3b2c70b5297a37a41f491b87f722561fd43b98eb5263647bc94b86b126de4acc0f6919321763ef47fe4d09a37a1f6c3f792370fee1fd49438f031e22342495d81ed26e534268de8f110fb61fbc3ee92370fee44ac3fa8f8726364a1c78191ef098207b474f87eb1a120f4c86587f90fc616e43f08e59090e103497587d722264e149a04e598fee1fd41e98f110fb607b474f87eb05721fbc3ee8e590fae4e34759937a9cb346f483e87f91e221f6c3ee87730ee23ad48f78ea309ca4f947929341234639647b08d350f463a546c14d09a0fa46f49438f03246e1fdc89587f51e221f6c0f68e9f0fd60ae46848ecd0fde1f743b98eb5263647bc260938726124d6419a903f25021f8c8d4848726f61f5c7518f772682468c72c8f611a6a1e8c80e8e951b021f8484b927d0ebe3e827bbd1bd20fa20cc91b87f722561fd40f687dd0ee639cc1a691f91eee1fe49f78ddca6f746f483e87f70fea3c443ed81ed1d3e1fac3f787dd0ee647bc889937b26824e146eec7e11f4640746ee8d26a3531fd478887db03da3a7c3f585550fde1f743b891ef081a3a8423f87d7228a444c9a0938522d21f82684c7db0fba44ac3fa8eb503ce0ae40f98d08a2571f748de92370fee44ac3f74fbb83e61f7298dc7dd237a4c6c91b87f71f761fd475a84c1235244e49438f031bae1fbc8ad87e11eb23acc79d90bd10960cd48fc928106ee3e3c3f187f91eee47b40568f0ca3db07cc9824f3b8fb6139c2998f3aa2b746f43f7931b1f761fd426091a922721a143f5915b1ffa47b498281ed0fb5456e759833922b6401a6ebd31b1bae386c3f791bd23521f6c20584e71f761fd475a9139250e130485a9023260a1f840ea93ac9c373eec98d87f5227207b47fe83390d0a1faa98dd31b0d0a1faa9f2c7f50fc207641a6834f1ade4cbc08781a127ca0e1470d531b8fba41f48de931b1ce63e1c91b87f71f761fd46b58eb523de13048d493010fda44e4943834d069e1fbc33d90910d6240048c8932b0fc6393c7e88f950ff20f5443c93050fb60ce40f690ba9f2b46f42dc8f950fc23c1c0d0932f0fb54c6e98d87ee9ab335646d48dd8a63746f498d84c1044e4c1298dd07d237a3e1c91b87f71f761fd46b58eb523de13048d493010fda44e49438f030fb649dc19c87ef26361f741e990cb050e1fe42dc87e11f8246f43f187ed23de4a1c33d92b521220c1c8cc91a32322428c9a08f8924ca3454727531ba37a48dc3fb8fbb1ad647bc26092871e0619ec95a90910d6240048c887dd0fc6468c7e68fd11a72393c6db932b1b1a1bdc3b182271d993eee8de92370fee1f7489587eea3531f748d486850fd5444e83e91bd1c02014c88951a39c02468a6eecd911f054e168de8e730fb6046c015914527de4e146b787f91bba1fb43da8fbaa35346f43eb87f5227248dc3fb92871e0613043f7912b1d6a46a43f185ad0fc24c6c98281d525114c6e3ed81d9263546a68de87ef0fea13048d483390fb607cc98251a9a37a48dc3fb87ef22561fd489c84c123523ff48f6930503da1f6a8d4c7ef0fea089c8de87d7250e3c0c26093050fb607b498d51a39e224d0291bc7dd040a48dc3fa83cf0ff244c40fc87e2a2a710148a98486a46f1fd48de92871e0647bc26092370fb607b43ee91a31e820d7c73e91f103f21f8a8f8d07d1f0e1f742d685b3250238742ca87e11f1e4a6c7b0834b23e1)) (q (ReplayFast.packedGroup 6 0x49b43f08f331c161f5c743802b018240d48628df31e363a5e3c78f9ca37b07d43ee51bb8fba16cc3db87e31f0639cc9a04ea78bc637ee3ee820b250e3cb43fb87d30fba07f47374feb9d5208847374e819d023fac3fb52f7a5ee37ea69ecd3d1d4d4c8e3fc8f3721061b2489c86f89be71f740fe87ef1be64c8c3f29305237537ce6f987ef0faa1f926f9c7ef04021f3c3fb4eeb9a52359c7755159a2b237cc8de4e55a2b2395283ed07d1d2d33b683e8cec9ddb4564776506da2b241b29efd3df237950068ac9400a77f4efc8de4ef7a2b23bda8c8d19123793a8e75191bca5534aa48de52fda5fa46f26b1d07d1ac54bbe97791bca0a341f4828530fa61e46f264dd07d19353f8e8de91591fc53bf683e8efc9e8f46f48ac8f46a76f45649db4e23a37a456471153d9a0fa4f629dad3b5237945368a691bca4f349e48de4c9fa2b2327a725d1591c9539368ac8e4ca5774aec8de525fa4be46f29a2d34523794cd699a91bc9e2f3c5c8de530da61a46f2981d07d260546ee8dd91bca5074a0c8de52b9a57246f295ed2bd23794b0e83e92c2a4f749ec8de526da0fa49b2902d2052379473e8e791bca447488c8de5231a0fa48c28e0d1c1237934b683e8d2ca2df41f48b7517ba2f646f27f7d1591fdd376e8ac8dda9f8b3f148de4f0b9e1646f280ad07d202940ce81991bca00340048de4f33a0fa3cca784cf0923793c1e78391bc9e4f41f47934f1ba0fa3c6a78fd07d1e3d3bd683e8ef49ddf3bbc8de4ee3a0fa3b8a770d07d1dc13b6676c91bca4cb10948de50eba0fa43aa70ace1523793ab675691bca1b741f486d525d898a46f267fc6b72379489e35091bc9fbb1abc8de519d8d4e46f28cbc6b1237938d621491bc9c8f11a48de4d29898646f2796c4c72379480e25291bca67b13048de4fc988aa46f29c0c463237932be24f91bca5ef128c8de4e0f892646f2909c48d237942be83e90aea15b41f485650c7a37a431c70582050fee1ac40fe87df23de115423484630fae484c70792f707aa088c3f787f9195e3a4c89c93810df54bde8de82050fee07f43ef92f71d6a431c909846908aa1ac40f987e3031e079c92887eb0fde191c7e4933d24061fe27e4d1bd218e07f43ef92f71d6a08143fb81e724a21fac3f78e0f0ee2155c90984630fae4d14234845503e61f8c6708e0b031e3f2419a8f2d1a523cd433c8e471c2a492c7398e349e5b46f40f3818f040a1fdc0fe87df218e484c97b87ef1d6a49443f592831c924a7a7e4d1bd1d6a49443f58ffd1f9244e49418f2d253d383e10287f70f9e1fba97bc2050fee4bdc3e787eea5ef46f40f3818f040a1fdc9c787f907aa392494f81fd0fbe431c90984630fae1ac40f987e31f3a4bdc8de87f70d62383c7bc5291a37a1fdc948919699c346f408d811919c21f5a863d0c703e61f8a863d0c703fa1f7a863d1bd040a1fdc8638c5f18da46740f3818f0fde3f7435887cf0ee61fe43c390fd244e4e6495f8cff0ee21ccc94e8a49261e07f45488eb503e62b5492e5227a0fa46f43fc90eb24da3bf42469226a4bb46f48ac85b3161a473c88c8e4d24c641c455185c7155a3be482d90731ca2419482587e114122e348db8bff098625ac9058df7193e288c5209195153e3aec82493c716b2442c92e82bb241200dc85d80bf038a05bc08e9265242a4f047eb525da37a13142d98b0d0b8e2ab42e585cd0fd649749d990771ff22a6c9dd8a3b1fea28cc9e28a190b264fa428285091b2949768de907d16be1fac6f38e5b236e2ffca028b5524ba2e148df8b7716ea361c69193210916436a67fd07d22b246f40fe8a911fba1fbc10287f7233a1fe43c38a49239e446472690c70ee21ac43e790fd0e664a749319071154628249878b8d236e394462f877317fe31b40c781e7067233fc9b793990fd62d7c51f8efd240a4aec82984c7098a25ac54f8b0d20ce4194825933d071a07cc56a905b0b8e172c83987e1155a443c9058ebb1bee412464f93c71446379c51d8e5b22c2395c7ea8b49168e4a947f087d7280617fc7a9902b0a360f9c6a4854321a94cf695f926f0ff1467610290c70fde3f740c781e707aa4674724929ea33b46f483e83d50fee1dcc75a87cf0d623bf4323936f1ede1faa863c1fd237a079c0c782050fee3f743f786b1218e1f3c8ce87f907aa4cf486e90a924663ed495f92a29f6b46f478886b11f6a4a0c79e87ea9f6b41f47da8e9d24d94cf68de907d0d623c3c2d4929f21d54cc68de907d0fee35949984fdd83e61f8c7ee82050fee4cf4848935d1b8d4cf607f83df031e079c72490c29fbb07cc3f182b901fe3ad41ef818f03ce392494490c29b8f46f43fb86b10bbe1f4c86e85a91f394a7e8de92bf253d4e3e8de86b10f9232d2716c025193202fa707c02b26de1fbc9c08e0ea24b44943cd4e8b9d1646f2845d08b0fad3b360f087f4a02741f480991bc9a37346c8de536794924eea781c3df0fe949de3f791bd24ee1f7c78187f7250e4d9c29982011d993c0e8de9367250e1304781905f0fdd4da68de86b126d24ae2781d2770fbe07f43ee53678fea49dc3ef93670fee082c3ee53678fba4d9c9438f0324ee46f43ed87df023238b474f87eb0d0a4e3c3f75367a37a4a1c78192770fbe4a343ed8e2d26ce382c22c87d7005604846e38fdd228a4cf486287eb1d660cd466187dd0fc6) (ReplayFast.packedGroup 6 0x4efc73987dd0fee3eac9438feb19661f8c7ce90a7a56a468c8534f9d99521f947d587df250e3cb473793bf0fee465c7ce8e471f924e2c3b187ee996732a43f28fab0fbe4a1c7968e6f277e1fdc8cb8f9d0b2e43747238fc927161d8c3f74dc78fee371c8484ca98fea1f740fe8ca91c161f7465987f70fbe47bc72393811f921f5c0f4884f271e07cc3f18e971db24a44724929ea5231f7c9488e970fba431c3ed8cb30fee465c6d58d251f3a4efc9c59003257241f46be8eaf1e6e1f84752853b1b364032801ce9703d21f7c3ee90c70fb61fdc8cb8dab277e44e479a8d791aee1fac01680c120061f84752853b1e22366c8d090e0a0074a2c0f48cb3277e39cc3fb91971a4a1f7479b900326454a460f487dd218e1f6c65993bf1ce61fdc8cb8d251f3a16043f092911e6e4a7c364938b264648d437c928b0fd644e401680c120071fbc93c8d3f200633bc66f908699531f7486387db19661fdc8cb8f9d19521fe465887df24663c3c6534cb183fa1f72653c84f03e61f8c2d4853b21d61f840ea929e99531f749c787f699671fdc3ee87f507aa4e3c3fc51cda39a482c3f04d9d8fea1f946ce87f71da61f543f74d9d8fca4a1c75353db9e0e4f6c7e651058fca3cb473752179f66485a942d2850fdd457e88b8e4d1412388c5108a4120c639848af4ff59ca23fd47308a9f20ce41949dd8a9b20d24412942c7f51e5a4a140f48fab0fbe07b49f387daa50b1f5494287f91f561f7c6ce87eb0fba32cc6548ca7196249dc92687f725663cb46de8fdb1e261f6c9f18fe9260a1f5c1ea802125c2382c7664f13a50a1fe46de8377195232c46538cb324ee3f6c7d587df250e3cb47f587dd249a1fdc95990c7004a04ec9828f13228a46cc2bc93ae9b7b4a143fc8dbd1b3a1fac79687e11fd249dc01287dd249a1fdc9598fab0fbe4a1c7f590c7260a46cc7778eb321c639f48b64eef8fc23eac3ef92870fba431c2db8e6f0a7214c492687f71f9e1ff495a9091232e191c97887e31fd63bbc1e98de11ce61cd4399875b23463f3429e85730aee36ec8aa90d09bc31f847d587df250e1f7486385b71cde14e429887fd249a1fdc8cb86472566378495e92cf2612364481f90f31b5e34f43a3914d1b7619e49118f351a8234b2777d2ef0dee3de46c68eef234639cc8c64fe98fba49347f452859e5a1f3493b92850fba49343fb92b31f561f7c9438cb31952329c6588feb19324c147f887db1f0e1f840128fdb027646cc70c8ed71fa24eba64cc7dd0b6607cc3f1516d8fea45b48764e2d97e62fc417991b70ff146ce3ed8e0b19c246cc0604d9d9b3a1fba9f0cfab0fe936763ea8d9d0fe947068e08e4e9b3b49dc01387dd1f560aec3ef92871b3a1f6c86381ed06723d8c9f08e2d19321f848b880c11fe23a7c70587f91e1639f476e4d9d8fde3eac3ef927705763cb498281e91b3a1f841128d56a5c31f847d587df250e0ddc93e92e09b3b1f74863924d1fd13d8e7b187daa54b3eac3fa4fc58fee1ce47e253a9a39e44647268e5316be1fac72887e1155a482c8848df72096392c5108a41232a4ea45528a9f1df23aec82d904920e64f1c8878de71cb6364c83b93b316aa50145c291bf1b0e4a9428f8dba9b27473c88c8e4d1c9628847fc8a9b26ce327c6c993c5149241b2972c11b25c9485e90b87e0a6cf3fd49b352679fda3eb493352cf8ee21fd476987f6a51b4a343fa5267993e499a6f0ced3277d4d2e93b934b1bc13a5e3fb919d1d2d3b4e92687dc9eb7025c8438f5b05660b6c7694cfd857633f2926cfab0fbe0814796924d260a1fba897d12f1e2549363f787db03da08147d587df250e3cb47c3928d249a1fb49678f1119c2043c08e8e7d1f9a3f446ce92d10b5a440c6fd923b1e021fe2968c1f90fc5367610283cf0ff2440c6ce52cf840a4b3c1e787f9220607e43f152cfa49a1fb43ed81ed10a23eac3ef92871e5a3e1c7f5928d259e4b448a28f8f2296367468b92411c4a16b49408053009a012466a8ccb1a261f843eb8fdb27023d3499a52d1a59e3eac3ef92871e5a3fac3ed81ed268a4b4476a8f4123e207e43f14ed59f561f7c9a28f2d215a3b540f6928d21724e5c0aa916b1d8e1f8c77387e122924a047ae52d18fb600ac3eb8fab0fbe4d1475092871e5a3fac0f68e9f0fd621441028f871c024d0486087e30b5a440c94091f10fc243747e6929b25a24e0c1fb90e726de4042967c7db03da0d7c19a90b983f21f8c94090b8a49b1f6c0f68fab0fbe4a1c7968feb249a0d7c19a938d0fae38d496783d9258949363ed81ed10a208147d587df250e3cb47c38feb251a4934786914b1b3a16b488192810ff23db41e792411a264cd49a28ce122894cd67a093af1d8e4cd4860524d90a208149438f2d1fd64a347c7914b1b3a16b488187e10ff204ec09b83cf1c4a493479385951e824ebc76393351a2d49367d587df250e3fac9c08ce10fae345c7008047009649349674f1799c24eba7c7c2051f1e1f8497881f90fc53c363ed81ed1e1a3a849a2802b006e3c5c6ba8f1123614a363ee8205076e0ed40fc87e3251a1f843f792b303b64a04816528da5e21f8a766c1db1fb603026fdc59521d53a9e79687d31fd53eae3ee820b1f563cb43f78ea71bf63aa476685330fba1f6c08c8e9f0fd64bbc3239277251a1fdc8cb92b31ef246f43f185ad2002)))) (q (q (q (ReplayFast.packedGroup 6 0x16cc3fc4dad9ebe1fdc3c787e51b5a4afc861925f04464efc75a81d50fee46746b08d690fde346c81f83770ff23a4c747900a9b5b1fdc3ee8dad0ff21f2486b4dad8fca07541ea82151e31435e9df917114921fdc9f0877124be46743c78e0f1ac235a47af8e9321ae36b494e87dd0fca431c50b81d5211634a44b5920b1c464eec54d8fe71bee327c92e8b0d223239347299071154641345048a211482465454f906720ca412c75a8c5f0fb62ffc63692a5171a4c946e88e3b208e1fbc9cc91570b9a172c2e38aad1d7641848319073278e442c6f38e5b1fc62dd431186250ffa3fe47a393b3280a2d545c28d8705763b143eb8fad1e4a3e8481f90bb03e62b549f84fada7c2139c2a18fad2071422e70787f7233a4cc479992351c1647bc8454fada2e229247f391191c9a282451087f727c21dc46cb93c514764eec54d8ff91ca641c4551904d1482465454f906720ca412c75d906120e6442c3ee9063278e379c72d8b591be62ffc707919d1ad235849928dd10a3635342cf8ad527a641dc64f93b31f5a50145aa8deb23ce2e147838f330b1e49747628d869ebf1f747af87e501fe0f7c0ea8e491e313d7e7af93bf0fee4fbc2d987f89ebf1fdc3ee8f5f0fca03fc7bf87c90ff13d7e3e987f6a7f71f24913cd611ad2489c9fd50899d4242247af8f90a7c31f743ef81fd27c21f92952c7dd254a081495292932187430c3fb52a5a54a1f9494a87ef0fee1f4c7968d651ad23ab46b090571d2d4a563f287ef0faa3b4c3fa50c38f9e1fba952d2a50fee430c3f287ef1d2e4a543c28d4f0fe94a963f790c30fca4a943ef8d651ad23ab499e93030fae49ac6ce906b0fba37446b087f51da61f343fc8f8706ee436c7ae81db05723f647c587e31e860d8492585ad2012214498690c1225e39ea99ed0c30fca4a943ef926b0fba374495f933d0fea3b4c15c87cd03f21fe43f193111ea949ae1ec87f4a1871f7410287f72526430c93587eea187430c79f821522a141ae861906b25b23cfe1ee83df07ae31b479f52d9a1861f9496c83d907a231749cc928d18dd4b663fb92d90e721fba96cd2dd25b21fe41e987f4a0d741ac3f28cf325963b247a892950fdd33ce83587e5254a1f7c6798e0f1e4e4932679c7dd03f21f8a835d06b0fde45443fb821519e64c3c3fc506b840a1f72762c02d1d8a41aa861d0c31f0e39243f250c3a18635946b48ead20d2502464d91510fca3b249658f391ea31fdc75a87d31ea24b643fc52cb8fee1ce43f74ec983b61fd28a8d15101fe074c78c87dc99371fdc6b28d691d5a326c3f287d31e5a4efc3fa8ec924fa1fe496c862d2015326e64d87e303e61f7264dc7f503b6326c95f8f2d1e321f7264dc7f71aca35a46b08c9b0c624b2c3e787eea49b1fd43f292a50fbe4a1c3ee8d651ba235840ed924d057238d43eb8f5b1e924afc89387e322de382c9348cfd1d4200ac3f587db0fde1f342998e070e421fe485b84e91ea2470c7c2512783f21f7271ac7dd249a4a943ef8e350fc6449c3f74f559c6a1f5a9a4d1c9219d41a6834885d25ba1f9476987f4a0d34b746b28d691d5a1fdc9df90690fca1fd43f78fc50f0a362c3fc93ef1e5a4d22834c7f50fee0f543fc90690fdd3c6678c87e4a0d31e1498750c3a18650263fa87dd040a1f9476987d50fdd436e0fc87dca02738048094e359aca35a47568e0f1c6a4e0486d50c3a1864a4c3fb87cf0fdd4a4e3ee81f30fee1f8c3c78fc50fdd45463fb91510fc61e3c74b87eea2a307cc3ee50c38fca430c3ef8fab0fe9430e8618b0b0fca1fdc3ee8a49171645447f391191c9a35a46b09325250e3c9c4b5920b1bee392c7818df1148241c49499053209a45c45528a9f20ce41948259409230628ec9dd8a9b20d24184839910b1eaa2b5c82493c726962ffc796935b276641dc7fc907b155a3fec2bd8a01193e413c3f7905f14314d2e94987f70fea4fbc3fc8785261e1fba7aac7e50fee1e3c3f78e978fee1f447e254098fca1fdc3f1878f28123f143f752938fca4a543f74f27a67a3c9a861c7e50fee1f4c6c88fc50fdd41b63ed8a1720d93c0e5108a23142e459464f500587b61fd2745c6471d153c2629d8f09200934fe89c90eca2e32a4c6f98a9099531fdc3e3910e9e17288452050a785721fd2793d1ef1e4d3c266f985709eff1f944278f7ea3f30eb48fc53bf8fde4efc3ed910f0fca4a1c3fb8f2d20bd4efe88787e50fea3eac9df8f090fc61fdc85387f503da443c3f28fab0fbe4a1c3ee8f0b19520ae49df8f090fc640cc9c091710fae4d0469f87eea14f4a1c75390a6a65b3aec8348aab1536482c71193baa21f3c243f181f30fb94efe73993be9fd707cc3f24f099e123fac7d587f4a217442c887932d16ad3fae3ee81fd0fc93c267848feb0fca1fd46548f0301fe07a472490c29e131f747f5884f0fc93fae7968feb0b5a1f827f5c7ef0fea076c3ef92871fd63c243eb92931d2e3d548f993050a6616cc3fc934b1d4200b46f292710fd613a48eb8e111b4e191c70f909721ba19e476c534b8fbe4a1c7f58533260a1fd40ed8ca92696382c6e34feba50e32a43fa90cb05723fac94287dd0fb6431c78581ed25e24dfc7378f8725021f843fc8fc31e863ae49ef87ef228a49e47b8813725361fb41a68d1123724302654cca90fe9429e94390a70fb932a665487e51e5a) (ReplayFast.packedGroup 6 0x486c7e48e9326ee4da43f0926f1a164c9407f91771f423cd469592291ab1486e8828787232e49b490d86c726d2342c9398fa0a2af4414724929ea2e3441490e87f70ee21dcc8cb8c6d22e239446f98eb5236e1fd48638a170fb6317c1ea83df0fde4e6471d8bff22ae411c76992bf1a52480c657896b03e626143f18ad5223238243c3921b1c9a1ccc5248e8d1cc63c947298fb3253a1f84556905b241644248af90731c4637dc82593c7221645849dd8c9f1bce2a6c7fc8cb9276650145aa916727e23b1415d90bb0fae40fc6ff8f069da744143fa87ef07be0f543fb87731da607cc914c7f7232e1f8c70487870eb2171c3f093251e36359c9144ed3a20a1fd41ef91971ef207cc3f14fdda20a1fdc8cb86311c1207cc3f14d6ba20a1fb46b587f71fba07cc3f18e090e721fba8bbd287220a3de407f8f191c9244126b5c20522093de67bc86f30dee35ac3608f1a9cab392c781521da50e2c32882c7e5250f4a1c3ea87eea50f4a1c88287ee9fdf3fbc90e8e549faf50148b38fd722ee1f6a882d1050fee3b4c3fa5105a20a48643b287611d66465c29987db1e5a36747858eb50fba1fd47d58ed3218e4acc0f687df1f0642ec8b690ed271a1dcc7408f8725021fe43eb87e30b721edc99393811e664c0c3f0914d0dee4ad43f68307061638049f28f692682468c9d78f891a72470479a9354a433465c88285330fb63cb478587dd24324a243ef87730fea4acc0f6928d1e2233847e692b51fa237ec97e87ed21224a2c9b786470ec63ff43f5932b006e3e048e050919e163ad488285330fb648647968f8725121f7c3b987f5256607b43ee928d021e33848488f111f9a3f448cb8dfb1a72464408d87d724ee1b1c7bc8d7b1ae61fe48c483d324a149de7858eb5220a14cc3ed92191e5a3e1c94487df0ee649dc3fa92b303da1f74946810f19c242447888fcd1fa2465c6fd8d392322453437b86790fd600dc92883391ec60c3c85d8ec1262546463f187f50fba46446db8e4f264a1f847f887f923f245b2946d1050a661f6c78592890fbe1fd40f692b3251a3cb490c8b0b232e367475a87dd1d3e1fac32393431d3a48c437b90cb259e38048cc90af1dc61fb46c88fc4a1971fd494090cb20594b3e7859171149214cc50c8773276a44647268e5320e22a8c3fa92770fb607b474f87eb0c8e2d7c959928d18da317c9678f87232e14e42988f2d1ca23ad44b592850fba1f8c56b91832682417451f8e732096414c7c190f3153e3a043da8daf20ce1fe486c929d20b645b41e987e115564edc5049073066a48bc2db90491442442c8e492ab278e28ec8678de727760c0c17782e515364fb46758ff91f9e1f5c83b8fe126063a8c9d98b8d1b8247ec9d552319b3a441429987db25121f7c3fa81ed26863a7474f87eb0c8e4a348cb87dd24621b7c8dd8e0121b21f849f585ad0fc64d047398f8321e6362c6d78d9f224a3d5a86ccf0b0fea14cc3ed8eb503da4acc3fc916d066a3a7c3f58647251a1dcc7c391970a623cb43ee93251e363b643f19091268246447398f8321e643646d78e4f228606840e0932f1dca0d34750802b1aea1fb29f5cf0b0fbe4a343b991971e5a1f743f085ad0fc64d047398f8321e64e2c6d78fc927d642446d19016a6873c2c94487df0fea441429987db03da367474f87eb0c8e4acc94692cf1e5a3e1c8cb8eb50fba3e6437e93431cc236148168ffd25020cd43f18e7f23761fe49f782f1268a38048608e7321e643649a453458fc21dcc8cb87db1e5a4ad48578557268a3a548b48e18a3773cb48dd86c7202539863fa81ed251a465c1e9830f0ff24fb48dd8e0125694d0e3fa903f0f7a4d0c81652899f561fd290cd1050a661f6c3ee90c70fe944163fa91050fba431c76987f71e161f6c299910524321f749598eb5251207cc3f14e2d9c5a3944884904b2216398454f8ebb20924f0a8fdd1fb1f7e3712989c7e10fb63c2c75a87f526260f4c2dc87f89e174efc76987f4a2ef075c8bb51c18fc61f948758f8723813a2e79a8e8aa0c341848394fb39ca641c45518ef920ce2ab454f8fb320a62824785518fa702463a6cec2211b39459e3f58b5f22cd4abe90592af0fc14c963ee9325233a1fd476982050fc94f868f78d2924d946763ee9325233a08143f2519d8faa1fba992c7f7264a1f943e987ef264a1f9479687f7233a4f849df87f5264a1f9495287ed1fce1f8c0ed8ea727de1fe43c28f831ce61f747d58eb5250e35a46b08d9d1cde4c143ad87db23323a4c9a08fa11e22338481f8fcd273a052c8bc4ea78fea1f943fb92b3277e3ad4943919d0fba35846b48ea71e5a466488293e70fb636349938f830ff24e2c9b7916c9b1b1f74739876326821bdc6708d8d21d54c963ee8fe703e61f8a7f3c7f50fee46746368a490fba4f849528b8d1fce44647268d691ac24c947af8bff1b5a4a1c7d587d324ee3cb462f8a91277e497c4b58e510ee2482c6fb8e4b1e0637c4520919520e22a9454f906720ca3a3c585910325e244148258fcb155a411c75d906320c2378c88587ef18824f9c89187630eb6286494e86f71872327c6c4902f19393a3e6d682250fee3d7c6d687d3277e3ad49f08d61233a49dc6b48f2d1d1e409475981db22821f7486387db1c1e3ccc3eb90910ac6155c9438fab1ba24f6c3f590890bca42ca747cdad07aa)) (q (ReplayFast.packedGroup 6 0x3bae7758f029ca339448324dfd9caa37f2996ce55265941b672a906c9feb39547fa4d939caa364a9d4ce552751456672a91589fc739547f14f479caa3d1a9e9ce5527a539de72a8e76a13b427493d4fed9caa3fb26edce551bb5405680a8f029e373c6c7814ee19dc23c0a82ec53b1e05342e3b98f02a4c71dc47814e479c8e3c0a7e4cfc91e0547be8f78f02a7034e04781526f8aba3c0a92bce5515353d9672a8a9ea27339545514ffd8a8a3c0a6d9c5571e05430e8b291811f6e4a1c3ee4fcb80561f5a8e3d16523023edc83d8c6d238e3f2c82387ef0fee465c86193bf24a21fac3238db31ffa44e47b286f3257e1f7487f92869b673c0c83d87f7277e1dc48b290bf188236ca8e3c7ef20f61fdc65492510fd6471c8cb91650fba3c443f1925724dd45968b287e31e221f728b2c7f922ca171c3f051659ca23c0c72a91cf22321fe483d87f70f0e31b471d9047264a459450492631a16286451087ef273229048ca8ca9243a4c3c54f8773239a1f745248e331e2241c456a8aa320ba419c8ed910b21da2ffc91491b71a5225ac2e38df7265a388c55693c92776500454d91cb1fad43b677a87f91f6e1f747dc8e3324dd342e6858f110fb9342e78193251a162b543fc907b0fee1e1c7db8c6d0fde4e6465487c7243a4c3c3b987ed239a43b45ff9197236e4af42e38eeb1ce6471c39987dd155a25ac91491ab26c23a4c9618545242643c488491f30a1235aa884ce511caa473c88c916524c629248388aa31df2476c5048df71dda29048ca8a9f1d764f246f391092216365c28e8d4d278a4b948219116a6c339447818e550fde4c948769229257e2b543fc907b0fee32a43b98d0b0b8e2ab48e7911922ca498c3c38a4920e22a8c77c91db141247343e391971dd625ac6fb8eed1482465454f8ebb2792379c884910b257a46dc5ff921d18da4e647db8fa126c21d1479293c5222e28ec8f38e2d1ab948a6781907b0fee465c3fc8ca90ee61f1c9148f78a1db41ec3fc87ef19523ad47db8fb9214e43b40af8ef50ff23edc9374d0ba0f61fe47db87f7207e1fbc6548d0b1f72429c9844d0b9e0641ec3fb87f9207e1fbc65487731d6a1f1c7db91970fba43fc3dd87bd1a16447c9b090bb20663acc77e81590fd638743238d5f1d324004284850519d94d8689c904b26c141ee87087dca0eb3c0c84e8fc920e9494675a9250a43b3c0c3fb8771195139467288e55a13a2a42781d09d0fbd3bb67768f030fc1445e88b8df71caa28ec90e93bb1ff62a6c83d8fed20ee4f5a77dce5122123bec8288ad6a20b1f8c50b93c5253a41b464f93d2a0a3473c88c8a491f654d4e3ac9352a4af4afc77a87c90f8648d28f9c7ef23e6495a954d2bf1a35427684e87dca1fb1fdc3e390fc9ac73c643fb8d29232e358c95490509e3343843ee53d7a0f24ecc9eb4fef9d661c847b787eaa6cb1fbc3e79364a397472c9d9521da43a3fba716d21d1c594a1e9438f189fd74a1c7f54ca9995244127fad21d1fe94ea690e93a8a71f4e3c882517b840a44129b4d3692209456690e9158a8034874a004f6f9ede44127f1d21d1fc54ece90e93b2a7a748749e9539998be4e6273bd21d1ced32d665a9104a6e34dc48824e499c92441287fce492209471e8e391049bf337e4882504798be411a6edd21d1bb541e690e90789c6f38dc882511f84464412719c84f22093c460f99104a13b07f48824ef581fe4412925c1d322093b6610a91049a97063c88250e1840a44126afcd5f1ace191c3e591fc9fbf0dcc3fa4fb185561fd28c0d10507aa1fd28c5d10503d21fd285fc3350fe942c61bb87f49f6f3edc8824f1f86661fd277ec3390fe93ee67dc9104a44f44140ea87f4a00b40148824e4d85661fd2825c2bb0fe94b9697287dca0cb4874832904aa0bb487482e904a9df7487477d904aa2134874884904aa22f445c7265119a2323932830d21d20c1476e90e91daa5db487497653c9a43a4f229dfc7f70f9e4efa745ce8b0f96489a977c64725de3bf2880d28722021fbc32387cf0fb61c8429d8fc91c8e16048cb8f99246a4e2c79a86bf1e3e1b0c2e190b1217e462c8c08fb0a16344142b18205277d42fe3ed8721217e42c429b8fdea31b44149c087d7005a3f247238e0b0fde1f3c75987db0fc216048cb853b0b8a4634870847708f2352c76c924b047a3bd43c7909d1e2242fc85885371c6607cc102841b1e3e3f1488f90fea31b4e043eb802d1c161fbc3e79197231646048c6917b1f6242bc70092650fda463c8bf92491d4a4ff43b891069e1344143f085811e12138c274919721d6484c29d90ad0f9e443c731877309f64f648708d7925ed4f86943910501fe392478c4d4b9c8e11e40488d4b1e354fee8cb93fb27c1342e9438d0b207e3ad43fa902d24aa1fac8398f19257e0ae494187eea0e73924882505ba20a4a1c7248f18a7c31b1c78d52fba5f61fd2775ceeb27c137f690e8dfd15463be482d9073273628fc8298a9f1d7641249e38de71ca24424825910b1c8a39345048a2114764eec54d8ff920ee4ecca028b55237e4f449479079276a499a6b5d1051ad63f748b881f3220a1fd43fb877322ae465c3f190c7210649b43639369227249f42e387e0a10744143b98eb51f923a4c9bb93690fc244e484150c7a20a1fd486387db0fee465c3f18e090f0e37cc3b9877122ae) (ReplayFast.packedGroup 5 0x327c9968d931e8e38b49e493b31b6a421c5ac9405227a3ec405f93d304a2459a9b1cf110fb937369c087f90b8e1f82915d3810ff248ac3ee8f11264a37349b18fb9270240143fb91970ff21fbc6af8ee10c8e4b748fe92131ffa473c95d896b22ca1f6c9058df7142e44645248fb31ca641c489c8e51243a43f4399929d0fba28245108a41232a3d94996906122164efc7bc925d257e481463693990f0e462c8db8bff19b22b549bb90f127922ab42e58d211b262d646f391051fc23d1c6cb8b5327664ea49e88ec520f248047f68ef71ff54d8e9b193710fb94d8e8c591971b9a4d8c3f093251e6a359c95f87dd21fe4a1a79ad3810ff21f247498f3521fe4da494f8e330fb94d8e9b19381a7021f5c9f08db30fb641ec3f78fcb0fee4efc8cb8d0b0f9e38dc8c092510fd64aec3238ed90fc2417497d8e4d01064d1c95f8d6725de4e2c80a926f1f8a38043ee8f171d361fb297dd3e11b661f6c76c8aab0fc241ec3f793bf1d6a46043fb8e3724a21fac97d8b5f1a16498c5ff93810fae4fd49578db51c7a1f6c8e38a190fba29246a58feb271a2b5485f9337242a37f2957d1cf223236cc50c8e530fb61fbc9f0907b0fee4efc8c08e3724a21fac95d896b1a164abc6fb8e4b1dda29048ca8f651db22aac75d87e10c8e1f3c93191972702471c5ff87d70fba29246a58feb20e24e3456a9139217e3be499b90611c4638b487f92bd253e359c9c54ed98fde41ec9df87f71c6e3ad476c87dc9b6736cc3f74d679ace35a478d4db38fba43846d9909d2302462c75a93e10fee1f7476c8e49250e4afc984903f1e113b668c08ed921624aa49434db38fba46048c58db30fc23b648589287257e43849844db3a13a36cc7238fc92302462c75a93e127021f5c87087f7232e498c3e793650fda43fc94392bf261240fc7ef90b123de191c7cc938b1a7e3cd495e8e732202057c85f8feb25ca39e470a51efa3de382c84e8eb52302462c97d93e127021f5c3f5904b005a37e47b7918d01814d963fb87cf213a465c7238fc923023ad47f7918b27c2190c7e2936527163aa487f929ea13b1f7487093bf0fdd4f867dc918b27c21f72925cfb924963bd49435381a7021f6c84e87e11db24604913917b257e4a1c3ee517b8fde4e043ed909d0fc242c4913918122f64c263fb93bf26123ad48538d1aa2f745ec3ee5381a70241ec3f787f723023edc77d92511a161fac781933121fe430c77a9283232e19e478d4f03a57e43fc8614efba0f64efc3f74e559caa3bea882ce552209414672a90509c5b3954716518da31a3c0a9fdd3fb1e0544068808f029e133c247814fb39caa3eca7bccf791e05))) (q (q (ReplayFast.packedGroup 4 0x3c648b287db1fde3a4c3e590ff2266359c8cb8ef50fb944ce3709133253d40069c091650fb6473c88c8a171ca63c6499291cd0ff21b1c8008d6312d637dc7258eed1482342c55691951eca39548288ebb20c2442c74987e1244e462c3f587ef0f9646dc5b087f718da4af4987921d232e4e6439987ed171a1f745248ee11e364a7483892bf24ba1b9464f913917fe4d9c7fa925716ee46bc7fc8d231d8a4bb47a392011bce4ecc5aa940527a246fc8ac8b49168e28cc9e2860f1aa5342e9c085c70ff14c969c087f9264a171c3f04ca9a7021fbc3fc8ca921c21f7278cc7dd0fde4e0478c8d0b19fe1fe43e38cb49deb43843fb4f198fee43843ee518ba3163c6495f8ef520ea4fec3fb90e10fb94fee9c087f90f92465c68593fb246941d678c8ef5257e4e048b287db0ff241d474587ee9e334e043fc8f1924c632a43f75263a4c61f7478c87f71a163bac7dc905a9dd73c643fb93810ff21f248cb8eeaa4c71f74524926327021fe49c790e10fed498e93190e10fed498e93190ff250d498e9318d0b27021fe43c38eb522ca1f6c50b91cf2232394c4b58dcd241637dc7258eed148246547b2905126c62b548ed9071227239448859325245638ec96e8fb9200a2ffc3f78c6d236e191c8cb92bd208e4e648fe87331b924ddc94e8aad1c46) (ReplayFast.packedGroup 3 0x32a69c091650fb6473c88c8a171ca63c6499291cd1dea34a44b58df71c963bb45208d0b155a46547b28e5520a23aec830910b0fc2489c6548eb523161fac82592090ff21fbc3e591b716c240fc92a90bb1f72401478f8bff0fee31b495e930f243a485c9cc87ed171a1f745248c9f1cee48548e8906d1b724bb47a38dcb27663d4ca028da49deb400468587e1244e4c946548eb527021fe43f787cb1e32462c3f58ef51f4240fc92a90050fee465c9b48d771e353bd668587e127021fe43f787cb21fe3bd43ee924b26a6438495e4ef5a32e3bd43ee5001a7021fe43df8d0b0fc2489c6548eb5200240143f793810ff2)) (q (ReplayFast.packedGroup 2 0x40046548fa10e821d148b287db239e446450b8e531e324c948e68ef51a5225ac6fb8e4b1dda29046858aad232a3d9472a90511d76418488592bf0fc2489c8c587eb236e3ee48028bff0fee31b495e930f243a4e647a987ed171a1f74524929d278a3f8c83691af25da3d1c7628de72766479c5aa8ddb27a1) (ReplayFast.packedGroup 1 0xfba3c443f193810ff2342c3c387f721c21f72685cd0b0fc2489c77a92bf21fe400494387dca0031fbc9c087f90f96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000200000000900010000000000000010000000000002000000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000200000000900010000000000000010000000000002000000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000200000000900010000000000000010000000000002000000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 61, 112, 172, 188, 191, 225, 248] 0x100000200000000900010000000000000010000000000002000000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 95 ≠ false
    have hv : Q7.OrbitH7.ext p d 95 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

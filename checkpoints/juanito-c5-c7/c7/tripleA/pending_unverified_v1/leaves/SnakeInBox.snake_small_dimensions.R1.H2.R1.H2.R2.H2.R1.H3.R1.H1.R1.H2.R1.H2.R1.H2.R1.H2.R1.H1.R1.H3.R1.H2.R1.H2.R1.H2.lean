import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb55632c4)) (.fork (leaf 0x1d62ec5582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xe0dba24c)) (.fork (leaf 0x1f23a4738c9) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xce595242)) (.fork (leaf 0x1d234464889) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0xf75e725a)) (.fork (leaf 0x7f07e) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1f23045c8b5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021f43c871) (leaf 0xecdd2254)) (.fork (leaf 0x4007c8f61e83605c078) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xd85a9248)) (.fork (leaf 0x1f23846c859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x13a26c4a88d) (leaf 0x102dfe260)) (leaf 0x1aa34c2a853)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 116 [115, 124, 100] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 20 3 (by decide))⟩,⟨(filled h 62 (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(inc h 17 3 (by decide))⟩,⟨(low h 124 [123, 122, 128, 108, 92, 60] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 108 [112, 124, 44] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 5 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xbad6e238)) (.fork (leaf 0x16e2d459893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xe6dc6250)) (.fork (leaf 0x1fe3bc6786f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd3da0246)) (.fork (leaf 0x1ba35469895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0xfc5f125c)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc758730c)) (.fork (leaf 0x400608bc1702c050040) (leaf 0x13a844))) (.fork (.fork (leaf 0x15222442809) (leaf 0xf1ddc3b6)) (.fork (leaf 0x4c018) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b1360)) (.fork (leaf 0x1fe3846f8d7) (leaf 0x142854))) (.fork (.fork (leaf 0x2c8550a614828c41022) (leaf 0x10960b264)) (leaf 0x1c237c6e8db)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 119 [127, 103, 55] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 10 2 (by decide))⟩,⟨(up h 106 [105, 110, 74] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 21 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 6 5 (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(prev h 18 6 (by decide))⟩,⟨(filled h 11 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 111 [112, 107, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 25 4 (by decide))⟩,(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb8569236)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xe3dc024e)) (.fork (leaf 0x1de3ac718ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd1d9c244)) (.fork (leaf 0x1a233c6388f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x13225442815) (leaf 0x12e82c)) (.fork (leaf 0x5209404805) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc3d8023c)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x11f637270))) (.fork (.fork (leaf 0x14621441803) (leaf 0xefdd8256)) (.fork (leaf 0x4007f8fa1ec3785f07e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x12581a)) (.fork (leaf 0x1c23746a89d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1822844e899) (leaf 0x105e04262)) (leaf 0x12a24c42883)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 117 [119, 113, 85] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 103 [104, 99, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 21 0 (by decide))⟩,⟨(cycle h [2, 4, 18, 20] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 5 5 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 18 2 (by decide))⟩,⟨(low h 127 [128, 125, 123, 111, 95, 63] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 110 [112, 106, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 80 [78, 76, 96] (by decide)),(inc h 24 4 (by decide))⟩,(cycle h [65, 66, 73, 74] (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbdd742e6)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252)) (.fork (leaf 0x1fe3e47b8d7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xd5da4346)) (.fork (leaf 0x1b235c64899) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xcad8e240)) (.fork (leaf 0x19a31442845) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x15a27446885) (leaf 0xf4de2258)) (.fork (leaf 0xc3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xf216424819) (leaf 0xdedb624c)) (.fork (leaf 0x400708de1b836050060) (leaf 0x145e84286))) (.fork (.fork (leaf 0x16e29c51827) (leaf 0x10be10266)) (leaf 0xb2d5e2ba)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 123 [124, 127, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 108 [107, 100, 76] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 5 (by decide))⟩,⟨(forced h 32 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 13 3 (by decide))⟩,⟨(low h 112 [111, 110, 108, 128, 80, 48] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 83 [81, 91, 19] (by decide)),(inc h 26 2 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x11b806)) (.fork (leaf 0x1da2c4568a5) (leaf 0x10f617268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe1dbc24e)) (.fork (leaf 0x3d03c0748e61c832054068) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x122894)) (.fork (leaf 0x1da374668c5) (leaf 0x12c651278))) (.fork (.fork (leaf 0x16a25449885) (leaf 0xf85e93d0)) (.fork (leaf 0x790da1ac35061092) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc1d7c23c)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021f438841) (leaf 0xee5d5254)) (.fork (leaf 0x1fe3ec5d87b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd95ab248)) (.fork (leaf 0x1f636c6989b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1318b2)) (leaf 0x1ce38c33863)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 2 (by decide))⟩,⟨(low h 116 [115, 114, 120, 100, 84, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 102 [98, 110, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(prev h 20 5 (by decide))⟩,⟨(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 5 1 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 125 [127, 93, 61] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 109 [105, 125, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xbc571238)) (.fork (leaf 0x16a2cc51893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e)) (.fork (leaf 0x1f23d4728b5) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd4da2342)) (.fork (leaf 0x1ae34c63897) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1b226444819) (leaf 0x12f8ae)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x120890)) (.fork (leaf 0x1ca334648c5) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19623c45883) (leaf 0xf35df258)) (.fork (leaf 0x5b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0xdd5b3364)) (.fork (leaf 0x1c2374688a1) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca2d4568a5) (leaf 0x10ae0e264)) (leaf 0xb0d5a2b2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 3 4 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 122 [124, 114, 90] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 10 4 (by decide))⟩,⟨(up h 107 [105, 99, 75] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 2 (by decide))⟩,⟨(filled h 26 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 112 [110, 104, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 82 [86, 90, 114] (by decide)),(inc h 25 7 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1822c456891) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe55c3250)) (.fork (leaf 0x1131ed) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd2d9e244)) (.fork (leaf 0x1c234464851) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0xfb5ef25c)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc4d82302)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x12e23c44887) (leaf 0xf0dda3b2)) (.fork (leaf 0x2023e4708c1) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0xdb5af35c)) (.fork (leaf 0x3b83f06e8da1a83304e05c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1c230450899) (leaf 0x132834)) (leaf 0x1622b4548a5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 2 (by decide))⟩,⟨(bitC h 53 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 7 (by decide))⟩,⟨(up h 104 [100, 112, 40] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 4 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(prev h 18 4 (by decide))⟩,⟨(up h 128 [124, 112, 96] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 12 3 (by decide))⟩,⟨(low h 110 [109, 106, 102, 126, 78, 46] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 25 0 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbed7623a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x13783e))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0xeb5cf252)) (.fork (leaf 0x1fe3dc5b877) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x124898)) (.fork (leaf 0x1f23846c8c9) (leaf 0x133e604be))) (.fork (.fork (leaf 0x17626c4581b) (leaf 0x1308b0)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x121892)) (.fork (leaf 0x1ae32463847) (leaf 0x12964b276))) (.fork (.fork (leaf 0x15a2744680d) (leaf 0xf5de43c6)) (.fork (leaf 0x73) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xdfdb824c)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d62ec568ab) (leaf 0x10ce12422)) (leaf 0xb3d60234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 4 2 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 123 [127, 91, 59] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 108 [112, 100, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 99 [100, 107, 35] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 19 7 (by decide))⟩,⟨(forced h 56 0 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 13 5 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 85 [86, 93, 117] (by decide)),(prev h 26 4 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb65652c8)) (.fork (leaf 0x1622b45588d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12781e)) (.fork (leaf 0x1f23c4748c9) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xcf597242)) (.fork (leaf 0x360680c918c31044048) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x13a25449885) (leaf 0xf7de825a)) (.fork (leaf 0x670ae13c24045086) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11e80c)) (.fork (leaf 0x1f23045c899) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021f43c841) (leaf 0xed5d3254)) (.fork (leaf 0x1fe3ec758bb) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xd8daa248)) (.fork (leaf 0x1ba36c6989b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x103e00260)) (leaf 0x1b634c2d853)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 116 [120, 124, 100] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 8 7 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 68, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(inc h 20 4 (by decide))⟩,⟨(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 125 [127, 117, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 109 [110, 105, 77] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xbbd70238)) (.fork (leaf 0x1762d4598a3) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe75c738c)) (.fork (leaf 0x114a27) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd45a1340)) (.fork (leaf 0x1be3646b8d3) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x13225c4a889) (leaf 0xfcdf225c)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xc8589310)) (.fork (leaf 0x400608be1782e050040) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19226444809) (leaf 0x12c828)) (.fork (leaf 0x54028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb2362)) (.fork (leaf 0x1fe3846f85f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x15a2a452825) (leaf 0x10a60d264)) (leaf 0x119882)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 15 6 (by decide))⟩,⟨(conC h 9 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 10 3 (by decide))⟩,⟨(up h 107 [108, 105, 111] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 21 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 6 7 (by decide))⟩,⟨(low h 96 [95, 94, 92, 80, 128, 32] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(filled h 19 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 111 [112, 127, 47] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 82 [84, 86, 18] (by decide)),(inc h 25 6 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1822c4568a9) (leaf 0x13583a))) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x128820)) (.fork (leaf 0x1da394668ad) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd259d244)) (.fork (leaf 0x1c2344678c9) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0xfadee25c)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc458123c)) (.fork (leaf 0x1fe3045f89f) (leaf 0x139842))) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0xf05d93b0)) (.fork (leaf 0x2023fc7c8c1) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0xdadae24a)) (.fork (leaf 0x1c23744e85d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c23045089d) (leaf 0x106e06262)) (leaf 0x1b23244c889)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 118 [114, 102, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 6 (by decide))⟩,⟨(up h 104 [103, 100, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(inc h 21 3 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 5 6 (by decide))⟩,⟨(up h 95 [96, 79, 127] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 18 3 (by decide))⟩,⟨(up h 128 [127, 124, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 12 2 (by decide))⟩,⟨(up h 110 [112, 78, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 80 [78, 96, 112] (by decide)),(inc h 24 6 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11d88a)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x11862926c))) (.fork (.fork (leaf 0x108177) (leaf 0xea5cd252)) (.fork (leaf 0x1fe3e47b877) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xd65a5348)) (.fork (leaf 0x1f23846c8d5) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x1005f925e)) (leaf 0xfa1741e81d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcbd90240)) (.fork (leaf 0x19e32463847) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x15a2344280d) (leaf 0xf55e33c4)) (.fork (leaf 0x6604c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b216424819) (leaf 0xdf5b724c)) (.fork (leaf 0x1ce39471863) (leaf 0x144858))) (.fork (.fork (leaf 0x1762b4558a3) (leaf 0x10c611420)) (leaf 0x11a804)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 123 [124, 127, 59] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 108 [106, 112, 124] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 7 (by decide))⟩,(cycle h [14, 30, 46, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 7 7 (by decide))⟩,⟨(up h 99 [100, 103, 35] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(prev h 19 6 (by decide))⟩,⟨(filled h 37 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 113 [114, 115, 49] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 85 [86, 81, 93] (by decide)),(prev h 26 3 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb7567236)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xe2dbe24e)) (.fork (leaf 0x1da3ac718ab) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd0d9a244)) (.fork (leaf 0x1da3746684d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x13a2644a815) (leaf 0xf8dea3d2)) (.fork (leaf 0x790ea1cc390610a2) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc2d7e23c)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x14621c42883) (leaf 0x12b826)) (.fork (leaf 0x4007f8f61dc3785f07e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd9dac248)) (.fork (leaf 0x1c23746d89d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1be27c4b88f) (leaf 0x105603262)) (leaf 0x1021f43886d)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 2 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 117 [118, 113, 85] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 102 [110, 118, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(prev h 20 6 (by decide))⟩,⟨(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(low h 127 [128, 123, 119, 111, 95, 63] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 110 [109, 112, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 79 [75, 71, 111] (by decide)),(inc h 24 3 (by decide))⟩,(cycle h [54, 56, 62, 64] (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xbcd722e2)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1298a2)) (.fork (leaf 0x1f23d45a875) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd55a3344)) (.fork (leaf 0x1f23846c8d7) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfe5f525e)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xc9d8c240)) (.fork (leaf 0x19a32462845) (leaf 0x126e46274))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xf3de03be)) (.fork (leaf 0x60040) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12689c)) (.fork (leaf 0x400708de1b034050060) (leaf 0x1438d6))) (.fork (.fork (leaf 0x15a29442825) (leaf 0x133836)) (leaf 0xb1d5c2b6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 122 [124, 90, 58] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 10 5 (by decide))⟩,⟨(up h 108 [107, 112, 124] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 22 3 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 19 3 (by decide))⟩,⟨(filled h 31 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(low h 112 [111, 108, 104, 128, 80, 48] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x11c808)) (.fork (leaf 0x1822c456831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xe5dc4386)) (.fork (leaf 0x1fe3bc7586f) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x123816)) (.fork (leaf 0x1151d1) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x13225c49817) (leaf 0xfbdf025c)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc6585308)) (.fork (leaf 0x1822e4588a1) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x14e25c47887) (leaf 0xf15db3b4)) (.fork (leaf 0x20238460881) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0xdbdb035e)) (.fork (leaf 0x1151dd) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1c230450891) (leaf 0x108e0a264)) (leaf 0x1f23d45c8b5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 15 3 (by decide))⟩,⟨(up h 119 [117, 127, 55] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(bitC h 39 1 4 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(inc h 21 5 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 6 3 (by decide))⟩,⟨(up h 96 [92, 88, 80] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(prev h 18 5 (by decide))⟩,⟨(up h 128 [112, 96, 64] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,⟨(bitC h 45 1 4 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 80 [72, 96, 112] (by decide)),(inc h 25 3 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xbfd7823a)) (.fork (leaf 0x1822e45b899) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12a8a4)) (.fork (leaf 0x4007c8f41d03605c078) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xd7da8248)) (.fork (leaf 0x1c236464859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1422744d895) (leaf 0x101dfc260)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xcd593242)) (.fork (leaf 0x1d2344648c7) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x12d8aa)) (.fork (leaf 0x7c078) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe05b924c)) (.fork (leaf 0x1d239c718c7) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d62b45582b) (leaf 0x10d613424)) (leaf 0xb45612c0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 4 4 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(low h 124 [122, 128, 116, 108, 92, 60] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 108 [112, 100, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 3 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 100 [99, 104, 116] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(filled h 59 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 115 [116, 113, 99] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 85 [86, 117, 21] (by decide)),(prev h 26 5 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb5d642c6)) (.fork (leaf 0x1622b4558a5) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe0dba372)) (.fork (leaf 0x1f23a4728c9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xced96242)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0xf75e73cc)) (.fork (leaf 0x2702e03c04005006) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc157b2f4)) (.fork (leaf 0x1f23045c8a9) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021f43c861) (leaf 0xecdd23a2)) (.fork (leaf 0x4007c8f61e83a06c078) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd85a9350)) (.fork (leaf 0x1b23244c859) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ba2744d88d) (leaf 0x1035ff260)) (leaf 0x1ae34c2b853)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 116 [114, 124, 100] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 8 6 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(prev h 20 3 (by decide))⟩,⟨(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 92 [96, 84, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(prev h 17 3 (by decide))⟩,⟨(low h 124 [123, 122, 128, 116, 108, 60] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 11 4 (by decide))⟩,⟨(up h 108 [100, 76, 44] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 78 [77, 70, 110] (by decide)),(inc h 23 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xbb56f238)) (.fork (leaf 0x16e2d459833) (leaf 0x114621440))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xe75c7250)) (.fork (leaf 0x1fe3bc5786f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd45a1246)) (.fork (leaf 0x1ea35469895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1422644b895) (leaf 0xfc5f13e0)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc7d8830e)) (.fork (leaf 0x400608be1782c050040) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x15226444809) (leaf 0xf25dd3b8)) (.fork (leaf 0x4e01c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0xdcdb224a)) (.fork (leaf 0x1fe3846f8cf) (leaf 0x1428d4))) (.fork (.fork (leaf 0x16a2b4528a3) (leaf 0x109e0c264)) (leaf 0x119802)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 119 [127, 87, 55] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 106 [105, 122, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 76 [75, 74, 80] (by decide)),(prev h 21 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 6 6 (by decide))⟩,⟨(low h 96 [95, 94, 88, 80, 128, 32] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 18 7 (by decide))⟩,⟨(filled h 13 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 111 [112, 103, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 82 [81, 86, 90] (by decide)),(inc h 25 5 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb85692d0)) (.fork (leaf 0x1822c4578ad) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xe45c124e)) (.fork (leaf 0x1da3ac668ad) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (.fork (leaf 0x19e32c6388f) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x16a2744a885) (leaf 0xfa5ed25c)) (.fork (leaf 0x11221404805) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc3d802fe)) (.fork (leaf 0x1822fc5b83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18a25446885) (leaf 0xf05d9256)) (.fork (leaf 0x2023fc7c8e1) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x12589a)) (.fork (leaf 0x1c23746689d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1422744c821) (leaf 0x106605262)) (leaf 0x16a2944a885)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 118 [117, 102, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 103 [101, 99, 71] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 21 2 (by decide))⟩,⟨(cycle h [2, 4, 66, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(inc h 18 3 (by decide))⟩,⟨(up h 128 [127, 124, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 110 [112, 102, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 80 [78, 76, 16] (by decide)),(inc h 24 5 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11d80a)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe9dcc252)) (.fork (leaf 0x1fe3e47b8b7) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xd65a5246)) (.fork (leaf 0x1f23646b899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0xffdf825e)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xcb58f240)) (.fork (leaf 0x1ae33c648c7) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a2b446885) (leaf 0xf55e3258)) (.fork (leaf 0x64048) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xdedb636a)) (.fork (leaf 0x400708de1b836068060) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce2dc53827) (leaf 0x10c611266)) (leaf 0xb355f2bc)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 123 [124, 127, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 10 7 (by decide))⟩,⟨(up h 108 [107, 124, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 22 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩,⟨(filled h 35 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 13 3 (by decide))⟩,⟨(low h 112 [111, 110, 108, 104, 128, 48] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 83 [91, 115, 19] (by decide)),(inc h 26 3 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11b886)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe25bd24e)) (.fork (leaf 0x1161e9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd0599244)) (.fork (leaf 0x1da3746688d) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x16a2744c895) (leaf 0xf8dea25a)) (.fork (leaf 0x3906a0cc19021022) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc257d23c)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2022043e871) (leaf 0xeedd63aa)) (.fork (leaf 0x1fe3dc778bf) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab354)) (.fork (leaf 0x1c23746d8cd) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x104e02262)) (leaf 0x1d638c35863)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 2 1 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩,⟨(bitC h 51 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 9 2 (by decide))⟩,⟨(up h 102 [110, 118, 70] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 20 6 (by decide))⟩,⟨(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 5 2 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 128] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 127 [123, 119, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 11 6 (by decide))⟩,⟨(up h 110 [109, 112, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 24 2 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xbc5712e0)) (.fork (leaf 0x1ea2d459895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x129822)) (.fork (leaf 0x1f23d46a8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3246)) (.fork (leaf 0x3d86f0d81ae3184b056) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3605c0a013225044018) (leaf 0xfddf425e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xc958b240)) (.fork (leaf 0x19a32462885) (leaf 0x126645274))) (.fork (.fork (leaf 0x15a23445885) (leaf 0xf3de0258)) (.fork (leaf 0x5d03a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x12681c)) (.fork (leaf 0x400708dc1b034050060) (leaf 0x143856))) (.fork (.fork (leaf 0x16a2b452825) (leaf 0x10ae0e41a)) (leaf 0xb155b2b4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 122 [124, 106, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 5 (by decide))⟩,⟨(low h 107 [108, 111, 99, 123, 75, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 22 2 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 7 2 (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(inc h 19 3 (by decide))⟩,⟨(filled h 28 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(low h 112 [110, 108, 104, 128, 80, 48] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 82 [86, 90, 18] (by decide)),(prev h 25 7 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xba56d2d8)) (.fork (leaf 0x1e2304588ad) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xe5dc4250)) (.fork (leaf 0x1161ed) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd2d9e33a)) (.fork (leaf 0x3a03c0688ce19832048050) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa2d44a885) (leaf 0xfb5ef3dc)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc5d84306)) (.fork (leaf 0x1822fc588a1) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18e23c43883) (leaf 0xf15db256)) (.fork (leaf 0x2023c4708c1) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe214424811) (leaf 0xdbdb024a)) (.fork (leaf 0x1141dd) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1822844c821) (leaf 0x108609264)) (leaf 0x1e23b4588ad)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩,⟨(bitC h 53 1 4 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,⟨(low h 104 [103, 102, 100, 120, 72, 40] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 74 [66, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 6 2 (by decide))⟩,⟨(up h 96 [95, 88, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(inc h 18 5 (by decide))⟩,⟨(up h 128 [120, 112, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,⟨(bitC h 45 1 3 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 80 [76, 96, 16] (by decide)),(inc h 25 2 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbf57723a)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1378be))) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x12a824)) (.fork (leaf 0x1f23dc7a8e9) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd75a7248)) (.fork (leaf 0x1c236464899) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b62ec4d81b) (leaf 0x1015fb260)) (leaf 0x1021c420831)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xccd92242)) (.fork (leaf 0x19231c43847) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x12d82a)) (.fork (leaf 0xf3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xdfdb836e)) (.fork (leaf 0x1ee3a4738e3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1762b45582b) (leaf 0x10d613266)) (leaf 0xb4561234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 124 [123, 122, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 11 2 (by decide))⟩,⟨(up h 108 [112, 100, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 77 [93, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩,(cycle h [24, 32, 56, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 8 2 (by decide))⟩,⟨(up h 99 [100, 67, 35] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(forced h 56 1 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 115 [116, 113, 123] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 85 [86, 93, 21] (by decide)),(inc h 26 5 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb6d662ca)) (.fork (leaf 0x1622b45288d) (leaf 0x134838))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12789e)) (.fork (leaf 0x1f23a464869) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x122814)) (.fork (leaf 0x1da374668cb) (leaf 0x12be50278))) (.fork (.fork (leaf 0x16a2744a893) (leaf 0xf85e925a)) (.fork (leaf 0x3905a0ac15021012) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x11e88c)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x138840))) (.fork (.fork (leaf 0x1021f438861) (leaf 0xeddd4254)) (.fork (leaf 0x1fe3ec6d8bb) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd8daa352)) (.fork (leaf 0x1be36c6989b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x131832)) (leaf 0x1ca38c32863)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 116 [124, 100, 52] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 102 [101, 110, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 5 (by decide))⟩,⟨(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 125 [127, 109, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 11 5 (by decide))⟩,⟨(up h 109 [111, 105, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xbbd702de)) (.fork (leaf 0x1762d459833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xe7dc8250)) (.fork (leaf 0x400788ee1d83a0680b0) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd4da2246)) (.fork (leaf 0x1be35c69897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b22644a819) (leaf 0x12f82e)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x120810)) (.fork (leaf 0x400608be1782e058040) (leaf 0x125643274))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12c8a8)) (.fork (leaf 0x5602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0xdd5b324a)) (.fork (leaf 0x116a2b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16a2b452885) (leaf 0x10a60d418)) (leaf 0xb0559232)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩,⟨(low h 120 [119, 118, 116, 128, 104, 88] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 107 [105, 111, 75] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩,⟨(filled h 21 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 12 7 (by decide))⟩,⟨(conC h 10 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 82 [86, 90, 66] (by decide)),(prev h 25 6 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb956b2d4)) (.fork (leaf 0x1622b454831) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1288a0)) (.fork (leaf 0x3d83f0780ed1d43906606c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd259d338)) (.fork (leaf 0x1e2384688c9) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x13a25442815) (leaf 0xfadee3da)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc4581300)) (.fork (leaf 0x1fe3045f83f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0xf0dda256)) (.fork (leaf 0x2023e478881) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdb5af24a)) (.fork (leaf 0x1ba3344e85d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1822844e821) (leaf 0x107607262)) (leaf 0x1722d44c895)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(low h 118 [117, 120, 114, 126, 102, 54] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 104 [100, 112, 120] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(prev h 21 3 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 95 [96, 127, 31] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 18 4 (by decide))⟩,⟨(up h 128 [124, 120, 64] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 80 [78, 96, 16] (by decide)),(inc h 24 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xbe57523a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xeadce252)) (.fork (leaf 0x1f23dc5b877) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x124818)) (.fork (leaf 0x1b235464899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x130830)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x121812)) (.fork (leaf 0x1ae32463887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0xf5de4258)) (.fork (leaf 0x70060) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b736c)) (.fork (leaf 0x1ce38c51863) (leaf 0x1448d8))) (.fork (.fork (leaf 0x15a2ac5182b) (leaf 0x10ce12266)) (leaf 0x11a884)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 4 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 123 [124, 91, 59] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 108 [106, 100, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 99 [100, 107, 67] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 7 (by decide))⟩,⟨(filled h 47 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 113 [115, 81, 49] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 85 [86, 81, 21] (by decide)),(inc h 26 4 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0xb7d68236)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xe35bf24e)) (.fork (leaf 0x1f63bc758e3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd159b244)) (.fork (leaf 0x370680cd1943104604c) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x16a2644a885) (leaf 0xf95eb3d4)) (.fork (leaf 0x10a20c02803) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc357f2fc)) (.fork (leaf 0x1822fc5d83f) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x14622c42883) (leaf 0x12b8a6)) (.fork (leaf 0x4007f8fa1dc3785f07e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd9dac356)) (.fork (leaf 0x1c23746a8cd) (leaf 0x140850))) (.fork (.fork (leaf 0x1c23045089f) (leaf 0x105603404)) (leaf 0x1021fc3886f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 117 [119, 113, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 9 4 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 70, 38] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(prev h 20 7 (by decide))⟩,⟨(cycle h [1, 2, 65, 66] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(low h 127 [128, 125, 119, 111, 95, 63] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 11 7 (by decide))⟩,⟨(up h 110 [112, 106, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 80 [79, 96, 112] (by decide)),(prev h 24 3 (by decide))⟩,(cycle h [55, 56, 63, 64] (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbd5732e4)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe8dca252)) (.fork (leaf 0x1fe3e47b8e7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xd5da4246)) (.fork (leaf 0x1f23646b8c9) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e05009912c25044018) (leaf 0xfedf625e)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0xca58d240)) (.fork (leaf 0x19231442845) (leaf 0x13b846))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xf45e1258)) (.fork (leaf 0x43) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1b21842c819) (leaf 0xde5b524c)) (.fork (leaf 0x400708de1b834050060) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e2a453827) (leaf 0x1338b6)) (leaf 0xb255d2b8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 2 (by decide))⟩,⟨(up h 123 [124, 127, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 108 [107, 100, 124] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 22 4 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩,⟨(forced h 32 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 13 2 (by decide))⟩,⟨(low h 112 [111, 110, 104, 128, 80, 48] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 26 1 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11c888)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xe65c5250)) (.fork (leaf 0x1fe3bc7386f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x123896)) (.fork (leaf 0x1ba3646a8d3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae2644b817) (leaf 0xfbdf03de)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc6d8630a)) (.fork (leaf 0x1822c450841) (leaf 0x12363f272))) (.fork (.fork (leaf 0x13222442809) (leaf 0xf1ddc256)) (.fork (leaf 0x42004) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0xdc5b124a)) (.fork (leaf 0x1fe3846f8db) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1c62ac538a3) (leaf 0x108e0a412)) (leaf 0x1c2374688cd)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 119 [115, 127, 55] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 106 [105, 108, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 75 [76, 107, 11] (by decide)),(prev h 21 5 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 6 4 (by decide))⟩,⟨(up h 96 [88, 80, 32] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 18 6 (by decide))⟩,⟨(filled h 1 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 111 [112, 109, 127] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 81 [83, 85, 113] (by decide)),(prev h 25 3 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc057923a)) (.fork (leaf 0x1f23045c8b7) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0xec5d1254)) (.fork (leaf 0x4007c8f61d03605c078) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xd7da834e)) (.fork (leaf 0x1f23846c899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1422744d88d) (leaf 0x1025fd260)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xcdd94242)) (.fork (leaf 0x1d2344648c5) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0xf6de625a)) (.fork (leaf 0x7e07c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1c619431823) (leaf 0xe05b9370)) (.fork (leaf 0x1de39c718a7) (leaf 0x14585a))) (.fork (.fork (leaf 0x1762ac5182b) (leaf 0x10de14266)) (leaf 0xb4d622c2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 4 5 (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(inc h 17 2 (by decide))⟩,⟨(low h 124 [123, 128, 116, 108, 92, 60] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(prev h 11 3 (by decide))⟩,⟨(up h 108 [112, 124, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 70] (by decide)),(inc h 23 4 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 100 [98, 104, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 2 (by decide))⟩,⟨(filled h 61 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 115 [113, 119, 83] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 85 [81, 93, 21] (by decide)),(inc h 26 6 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fa44ac06103a60d8a449c2df0fe122461bb82df059a0bc2447c29901be0dda446c337066a0da40988380911707a40f187f491130bb41bb488782720d241c0488585820afc15c8047003e0dca441c361003600941af818f035521161b6884504c122063c1879290032004366487f90021b2a43ec8010d9121ee40086c68fff1ffc2da48798ffe16ca43bc7ff0b6121d63ff85ae90e71ffc2d648718ffe16aa418c8310a9520a6414853690df20a429a486d905214ca435c8290a6121a6414852e8ffb1ff428848678ffa143a432c7fd0a19218e3fe850a90c31ff4284482f905e13fa42fc82f09f920ae41584e090bb20ac26f4827904e12a242dc827094d20fe41f848c90b320fc2454803900611f242bc80308f51e5e3cb846c90ab1e5c23548239046117241cc8390895214e41c84488ff31fe421c48518ff210da3fbc7f7081d213e3fb840c903f207c1fe484d903e0fea425c78507cd21261bc8132908f0dbc05f47cf86ee0bac17687cf07c21fc2422c1db00be0d82421c26706d92106041836490770ccc19f4795823e04843f948018d86200436247ff8b4e1ffc2d4482f9056139441787949057209c415883a905f20ac41784b0904f20fc413848e9057209c4158492907f121c244883d907a0d8c0c6819706c200d41af483d806e00cc1af819106c120ee25684c5098e20842534827904e200c23f4827904e1e5c23748279046209c22f48239072208c2264839888a111c419c83306c605e41b3483380560d7c0ba8366906320a44188538905314ac402852c906320c4417882b0a4e145428b88371052132425784b1093a127c2488487091201040d1836090531ff44188823104e1e5c41588030a4e20dc2948511106a13f42718829089a117c419846f08fe124a41bc5170a2a12dc1d784b8906b145c28a84eb076613b2419c823104e1e5c40185170a2a138c27284d109a613142568829089a117c237847f091e121c2448055037a0d8a414c4d309a2145c28a8445088e015c0df836290631ff441885128ffb14143fe8506906320c4415882f0a02140c27584ed10521244258879509c620b626883b109a51e563ca84c8905313b4275848707561222417c82b105e125a415c82b10061202415c82b0f2e11c2415c82710561182418c8231061209e4118827089d208e41187f90875208e41187f7103e1094213841d083e103c1fd83f507260fda418c831104e20ac41788030f2e13a43ca84c909ce134c268844f08c211c42408497096212442498487091211fc237845f089a1114223805903820d8a3cac82f10461fe4413882b0f2e200c4108795104a125421284af0876132c22784ab08c212442388480905f20bc4018482905f20bc3cb8472905f20ac41784629057209c4158452904f209c3fc843c904f208c413842a90471fdc41184108fef10243fb840a904b12e441284b6906320c44018797105e20ac3fc8827099a133c25b84b9104212bc3ca8495090611cc2318453087a10a4412c41d0736107a3cac4b9096e121c1d48488904312e425b849d075a127a418c831105620bc40187970ff2208c25984b5093a127c410843d08a6118c2398483092a125c2438489090211c4230844f08761e542088425083a107c02181a506c11e562048795081520864138823085210ac20f84110f66102a418c83110061e5c417882b0ff2209c411881f0932126c243848308e6118c2288453088a10f4214842b083a104c00883f507f520ae3fc882b087d1fe621987f9086920c640188310909200e23b880308f120c63cb883108e91e5e23387fb08d120c6417883108c920be417882b08aa115c222843f08661e5c21a4831906220bc22c4831906220842214831906220942184831906220a420d4831906220b420348318f221e3c1f9482f904220ac2204821904a208421748259052209420c4829905a20a4202482d8f1e1e341f8482b9042209c2164821904a208420b48259052209420148298f1a1e2c1f748279042208c20a4821904a208420048258f161e241f648239042207c1ff48218f121e1c1f5481f8f0e1e141f4481d8ec20de43af48139026197a40dc8130cb92066409865a902f204c32c48158cae204e1b78654902300241e5800a901f00241e4800a901b00241e3800a901700141e28006901300141e18006900f00141e08006900b00241db800a900700141d38006900300041d280028fff00041d180028ffb00041d080028ff700041cf80028ff300041ce80028fef00041cb80028feb0dec1b8838c8fe70de41b7838a8fe30dc41bd83888fdf0dbc1bc83868fdb0c4400547eb861e002a3f4c30d00151f9e17f800a8fcb0bf400547e385f6002a3f0c00b05ee00223efc00b05ea00223eec2c9000d1f6e16380068fb30b1400347d78552001a3eac2a7000d1f4e15280068fa30a8c00347cf8542001a3e6c29f000d1f2e14980028f930a4400147c783be002a3e2c1cd00051f0e0c180068f83060400347bf82fe001a3dec17d000d1eee0bd80068f7305a400147b782ba000a3dac15b00051ece0ac80028f63046400447af820e00223d6c10500111eae08180088f530024080800a8f4f002407f800a8f4b002407e800a8f47039c00247a1800a038c003479f800a0384003479d819e00023cdc06500111e6601780048f2f009c00047958026) (ReplayFast.packedGroup 6 0x2406480881d11fd24a649489249227244c44349299252249a489c913120924a649488ba9227244c40749298e5224a2489c727122524be497892a926324c44964917922e2452497c92f116524c649888b4922f245c451492f925e1bf2498c9310df5245e48b86f8925f24bc45e4931926222fa48bc917116d24be36f892e92631b7449849178db6245a49bc937124124e649c8932927724ec49a49499292251a4a5c94b11d525362f8894c8fff1ffc491487990f2250a43bc877128921d643a895290e721cc4aa49199232164c43848698a3221a2430c4ef10c1208e411883e90ab215442c48239046200a42ac85510ad208e411879690ab215422d885308422142427c84f10960fe2420c0ed109a0dca46ac8d506fd217e165885e9107220c1b048cf9122233a3d5c7ab1081238e471836c933723ec184499981260da24cbc24b06d52656132836c932708341b34991841e0d9a4c7c26306d92636123836a93170d341c0498983920d8a4c3c07f06c9261619f837c93070d0c1be498184920daa4bfc23906d125f6177837692f70bcc1bb497985e20dda4bbc28f06e925d640281e092e720241554849911a2122406c80d05f125c602583608ff71fec016496f838e0d8a4b6c1c506c525ae0ab835e92d301241b04967809a0d824b2c1ab06c1258e02d8362900f201c0724961819a0dd24afc2eb06ed25760d6836092b70a141b947c785060dca3f6c7ed0f8d25661b681d504c9255e010815f06c11ff601c803d0fdd2376191832107091f1e3f387c6911b223446e47cd838a23843e687d90ff91fde3fb8422923324642dd4955923216f24a9c9190b7d2546303860a929f181c306494d8c0e18224a5c62d0c5d2526316863091d723ac31e494791d618fa48bc9170dc9245648a870c9227244c3974905920a1cfa443c8870e8d251648c85c0928724642e149418c0e183a49fc6070c2124f63038612927718b431949398c5a18d249bc62d0c6d24d64758640926723ac3214931922e1b9a497c9170dd124b648a870e92572454388492992261cc2493c9050e8124964438748924724642e2492191d6191246fc8df0eed20a6414854891ff23fc3b3490192021db2418c8310ac5247e0fe81f70fe9247640f822f03361fc2446c12d111a0df248dc14f029a0e1242fc35f059e09ac14587f102aa0f440ab482f802e0d7a426c2bd06ee0b0c0778360903f08cc3df822e8ffb1f0c3f847c78f8e1fd241bc1b103661fc23fcc23507ba08c241cc20b06cd20d602987ee904b20942604831906220a64148835104e20fc4018797104620e43fc87f70846107c41b83650ffa0d7c00e841c8ffb20d4413883f10061e5c41188390ff21fdc211841f0ffa0d840af841c906f20d4413883f10061e5c41188390ff21fdc211841f083a1ff40b183608ffb20d4413883f10061e5c41188390ff21fdc211841d0ffa148c28a885b008a127241ac83510561ff42918837098120d63fe852510ce148c41a84f8904b2094410885b0985209641287f708461fe441c88230f2e200c41f882109451fde3fb881f10960f941f1884d07ea0e3c1fb47fd8ffa20bc42e84d309a2217c27583b109d9246648c83650b6e021c2dc491986ce16e410b85b691d723ac1b5891906da18ec051863891d723ac1c0863b04b218e248cc63b11da18e2475c63b11d618e248bc6e1100e1b8a48ac37f122a0d8c38480fb0e15245638588ad0e11244e395880d0e59241639e88fb0e75221e3a188110e89237e46f836b06fe1dd4443877291bf1dd446f877291ff23fc1bf49018ed21dac48088dd91ba0e02480c901120a0df2488c66104da198a487c66f0ce209ec13a83848fe7042c3f9490d802e01fa485c7f3118d242611b8368920f088c0478368920b1da4096876a920709dc13988c892031da4446876a91ff1d8c46a876491fb15340f7854e91f7043c089837d060e0dca47cc15506bd23de3fc883891eb1984138866291e719bc33880b9017a0e0a474c34f070123b647688e891e30dd4065839501991fce03c80730fe523be045808f046923b6053824f06d5220e0d5888302ca0dca475c0a501520db4474c25306d1239e1bb82ef0fa60baa472c25704a20da4039808d115d238e126826491bb237419c836891c3072c1b148df91be04f41c048df86920dfc09d836a91bb2234097837c91b706bc1b048d9867a0df246bc09506d12356095832d06f91f7e05780c88fc31f843ef8123119a0e02469c04706c123460618372919f0ddc17582ed05a20b843f848cd863a0c7c3fa48cb82da05bc1c248c9842608641c248c5842a08744628364918f02041b248c5822a0202461c367062607e410647ab86ca02043d581090fe5230607a837290770df41a9883a916f22dc377480f901e1cda45fc8b70de122f645b86f29177203c39c48b986c60b340d981c6916f1bac40486ec901f1ccc40787348f5b07e43d648a391461c0a45ac8a30e0922ce45187069163061c0cc87f0915f025c1b448ad85ae0dfc07c83748fd30d9c10582110fd21eb2455c215043a2102454c36d03aa0d6413048a7818a0dca452c0eb01d21fba451c6ff10161c02450c34106f9227e16982d506fe046c064489d86ca019c039884091370d441c047ad83ea1fd23cdc36500fe02043cd87ad0fe5226600c816106bd225e1b28117003e)) (q (ReplayFast.packedGroup 6 0x244e4f1891292ab272c4aa49179396245a42ac9cd1352215242ec9a90a8920b64d48546905320a42b047db8f821f643f8488d911a04dc4c2497d86ca01a43dc48e792be239c4be82b50fb5226644c895706c920c644987f1068e226a41bc363106e2622495c3810666262a43dc01706c11fee06d80150ff5248e491887b139e24aa4d9c09f1365219e41488670ace1594418854d0772153a413c9cd104e13b4275882d10b9273e35789cf0d61272e37a89cb06e61bdc420890506ed210637a88410ded272e37a884d0ded278e3a689e30e9520a641489a993520d7c4e583650a7a01b429d49a986ce14f40f6853a939714ec4e5853c939b107c4e6837313520d940b3841c939b107c4e68361004610724e6c41f083a26a40b183649063157c418485d909621723ddc7bb139a0dca4f2c3311309278e08e837e93c3198405a8662933b22d448c485b90b620844ce4981931a1f0c4c049df86d61eb44c049dd937e25fa4c8c36713260f644c849db86ee0a54171897a8f2b25b43de896e900b1d543a988050f29276633883bd0cdd275e33080b70cc5275626981b509a126de4a58585136e25424e9c5d10bc126de4db85e093a3127401f849e939f1a6c1df8698939b1984137866293930d8400f89c8909f19c405d866e903b20740a8884e939707941b349c981e2234a4e3c69b018e1a624e2c28104fe23e24e1c8090fe126b608889ac921b01a448648a586c2007c45288d292c31c4c1728714937f07cc4df479d86ea0344094879d12c127060c281950fe126fe0f887f4937b246c4ba49bb86c61fc441b818511c125c61b089710732259a4dcc31d025126de43985d08f77198405886628f7f1efc3dd47db8fb61fc23ddc7bb121126d610e83669367062c1b149b1840207fc3fa49af81aa035c46748078156201a4d6c0d30251208e1bb8893104526ae1bb889312f1247e2be891f0af51fce1b980d311a1242e1c8806b121522ae10e821511561fcc4c349a9883a255c20f49078b8e241c2e449a78eaa1e543a9482390460dda466c54f00f61532449c2e11125201640288cc915f134c02884d08f5f235c3d788ae904725e41ef88888fbf1f7c1ba492586020c0c3fa480d86520c0c134880c90a7214c1be49278eaa23343a947e391b21f8c4504853865e0c044c249538cfa19ec4a986910d1a1a9c351894512861b5c36a885312aa1c8c49448c9849a0daa4abc01d12ae0d7a3dcc365003e04444c347b58f6a1ee4464486b8f621e6a482c0f305820df245dc0dd06e5203e34386a092571a1c34e48b38cca19ca40ac6650ced215642a88149243248440a494f8bba253a4a6c5dd1299246648c85cc916b15ac2c048a38a82154a434c5410ab12186430886890ab215445188b5116624ac40788bb120a21ac493882512491fde3fb882290a31fdc42848278fee209a425c7f7109521563fb885491471fdc45148b58fee22d2459c7f7116524ae3fb892a901f1fdc40748bb8fee22ea482c7f7120921ae3fb886a924f1fdc49349258fee249247bc7f711ed23fe3fb88fe904b1fdc412499d8fee267242dc7f710b5269617382dc93470b9c14e49a1864a0c624cfc125018120ae0928070904f209c415484b904e136a4cec8271339216e42d884a90a3216c42848f791ee135a47fc8ff09ad208e41184d6933b23dc26e484b91fe1372428c82309b92096411882491bf237c3bd49018eb22402498c757120124a64948750925f24bc4984853925e1c6a400c6ad1001254e35589528f2f1a0434a48578cfe1a5249bc6810d2d204e409866c927b24f449b4947927a251a45bc8b7128d200e2eb85e8910f175c2f547ff8b1e1ffa418c8310af1219e418857690bb2174433482b9056221a47bc8f70979208e41184bc91ff208c47f48598efa1dfa427c3f5109d20fe1fb884e903b0fd440e487187ee2072489c9130e9d24c6498871c92ab24c438c4917922e1c5a411c8230945209e411882691ef208c47b48df8ee2237a480c75d120124a63928928925f1b6449748018d8220024a9c6bf100121fe35e887e928b1aec43f487d8d7221f24a1c6b710f921ee35a887a92471acc43d48138ca6204a40dc65110352066327881891d7193440c48178c96205a40ac649102924de3158936928f18a449b49398c4e24e249ac625127124ee311893a9267188449d49498c3e25224a5c61d1291215642a894a924318644a5485590aa186a49ec605127922de301893c927f180449f48bf8bfe24fa4a0c5fd128122f62fd8940929f17e44a749518bee253a451c8a312a125362f9895090ab21544a648a38bea215642a85da916b177c42ac8550b9522ce42a85ce8fff16943ff48798b4621e248ac5a110f121de2cf8876925b167443b48758b3621d2439c59910e924ae495887292331654439485590aa2462495c59710ab21542bf480f8b06215642a8568917715b442ac8550aa124162aa885590aa14fa435c8550a8521be290886e90db147c4364927924e21aa434c51b10d5215642a8868924f215428e486789f6219a443c4f910cd219627b886490c713d44324925924a218a430c4f110c5215642a8860924b13cc42ac85509a9209642a84d8904f209c412485b90b6209242ac855097523fe25f885590aa128247bc85509491fde3fb88f691031e04440484f87c6213a40ec3e5109d) (ReplayFast.packedGroup 6 0x22741af891b12ea25ac3db816b11b91efe3d584b906c2159c1b2883d06d217b41bf8149028e04fc0a0836d0c8e27541bb871f07020df411d825111020ccc442895910b21efc4c1890109da23ec11687d104560ca443485d9112625fc433892b11361f9c3f687eb0fea15f44df89dd1052269c4638571003e005c2c383730d06207443c885b105a218c2f289d3117e155c49e856f1026161443b89d70bc622f449c881b112a1e5c42d886313a6155c2b7838112c217b404d83670b220dac30a890710e620c44998817103227bc4dd890913da250c2f0849d0cf62764412868d10c21aa4451880110f9273e1b588531306236419887d104560ca43ee89ce913b0d9400b889c901b0d7c1b38375101a09ac0b987e90f5a256c4b588c3043226443e587f512ee246c139885e8f3325c43cc88a493c70cc43f8882f103f062440f899b06bd20be1b289e907a620ba43fc373003e1fca3e7c7cf111127561b689d506ba0dda4eac14706fd2196431886509da27544e649cf8fe21eb43de89969367218445147ab8f5626cc1bf47ab8f560df41b689cf07020d541eb837f01360dac47181d9028e0dda4e7c13f06fd1eae0a0837e91570ddc44780d311120aec1b9499d916a205c48c89ed129a19ec490899c913b0d9444e88ab0f5601f4485499d8d262052406c1e91019205640a868f133a1aa440089ce9387249c49848af89a2253c45789c290fb1d6c4a8894b102e27b433a86890d4a21f44e7887f13c624c449789550eaa1d4c39187e11226247c39088b5122e24644f5894d101e248445949b18afa26c42bd492386e61a0c4878922929f134c41a84d092471a3449149418ace0d942c2887313de17844a0894f1266252c4758817128627b44a248f3939a21824a4c9a70ae223d448a882d0bca22fc428886313a6155c2b78589125a275c2f188bd1272206c44a858510e627bc2f08951127623ac4a1867d0d22219c49e88130f2e0d7c4e688611146252440b89ed0cf61a343548801139e1a2433a881511e621c442a4911922221d2483c907136d2676488899c93a7274c4364949920e2522430c9d310c122ce48888b2902b244440a4855920e274c42a48139222204a48cc9071231219e43389071005221e4838867110d27be48385d093db244433349eb93d61b4a414c8290b15209e413855c91eb20a42c649d7920e174a416c9070ba9250e4888668912b244433549e393d61b52497c9eb0dad269e413855a915f134c45789a6928b19f449b89eb0cfa19ec34986a7128a200449789e30daa22544a149a5862e0b644d2831a91fb0ddc38f8961139d248e33a8689139f27ac4e7480f901e248a4e7c6a5139d253e4838951129e17b448c88cd114622d2433c8290b22219a414c8271052156c47e8369105a23342b248fd904e20a42ad882d11fa159a488c91106e6275c47a837493c307a4194822e8f9f0ddc17087ce904f209c4e9c5170f6a145243ac9eb120e17642c288770ba6178c45e893311d619a44f18667102e252c45a895110ea274a47ac8f513c20d7a4d3c1bb06d5276633e86910d261a0c4ec86788f4b1ea43d2885911be269c49849eb8da2223c367480781d603dc40349e983d60d9a460c367136a081c10182091321250e33a89430d1e1a8a426c84d11811e8e26984d100a61e8a4dbc36b0c2a24a44db48bb86c60b4c45d47dd86d61eb43ee89de93cf034c3ef482386ee0d4c411490585720dca406c31510191f763ee899692030df419983551141211602e884490f7064c0c5887b06bd1ffe1b082bf0ffd210610a8243108522ee0bb896c911f223c45d496986c2007c4b448ad915a21041b149cb936a272c4c349dd93ba0da244ac68513b21a0a3dac7b5112a0d82484c369034224223f7c37f0fde051c1bb47ef86fe1fbc1b681d501420d8a3f7c09d06fd1e8e4b387a30fdd244e4898900905320a42ba482d905215ca413c8271059210607d837e8f6b017c1b181d700c60db244ac1db112a0db2418c8310701242e48583648f9b1f341b147f78fee0d8a464c09d1191243648683648f971f2c3da498393060df240ec81d06bd21be40887f490e320fc0068870933b1a24345899d0d0921a63b7877911bd24464eb891106e91fde0e8818b12d926d64da808906d91ffe0ec89648f770db411e89a384a2265244fc89f05a60dd24cdc90d06c91e8e46987a312cd1f261e7812890bb23ec4e588d8933b1a0c4ec88b2932723ec4e58984906b013c41a49cf90fe24bc36a887d928621f44e7869e8fdf1e643f7499186ce26444a989929307260c1ee8984910b221415f83609293252c4a48617129a24a44ce486d90da2172494c57d03f615ea497c6d7125e25544944847844a1fe23cec79d108d1f9613e87e50f92266c14d89a30615275e4eb87bb06bd24a63918928937f153c4df854c92a707ac0f3882f905e261a3cac7950fe9241e2e385c9120e089c1b548e78afa15ec0fd808506d51e564458225046526ee33882790cdd27064b687db11c122e645c8363138226ec168896c92df0ddc4b7879511cd272e10a810d06c923261b68099119226524f1c9e31396254a433c8670ffd27364e687f690a3273442848f7939a23da47fc9cd11fd20964e6882490b7273442d49a9935221a2413c82710dd212e4e6884a925f272c49748a39352228a494c9e31251))) (q (q (ReplayFast.packedGroup 6 0x90411789e911821ee4482885c91130ddc17182951111237e42188df06da1efc1bf8141028e0df41bb824503b22654126809b06d5237e46f8377028e0dfa46fc8430f7e237c44287ef06fa05041bf47ef86ce0db43df899d1086237c3f7837f066609741b087bf10f227443fc821f01360daa4e8c21506ca26d44f488c10f7224144c948df91be0df40a0837e91bf237c050837e91bf0db43df884304820dfc46f88e301360daa46fc36d06ce1efc4ce821b06fe05043b78779110204fc42c88df0c8e08542b3836506d223342f78147065212e41b089d110861d6c43c87b503aa13b44d383730d0a04443cf88c1013624a24d3c64706ce0db43df899d042a159c1b281d509da096c3da821b06fe05043b78779110204fc42c88df028e1c7c19583290482210c4b0875b0432084c43c82b910a6269c04d837e934f16441b488cd134e15c447a8915105a17642f288870bde22fc49e881309720d844e8885110c6274c2ab856f0b1224b44eb85e3117a24e440d889506ce247c2c2887313de17844a8893b11d6250c33e893706d6252c3d689270fea24c41a289d9136226043cf88a3115e23ca494c5d90b220d9c1b58929108e270a3cfc3610f3e1e8401888a490870e0409f837e933b26740a0837e933b0db44ce837d108609341b5809b06fd21960a3837691f305c447c484190a61fd24cec381027e0dfa4a5c1e3108d27961be82b313c926c61b586151362252c4ce487990f2026c1bf487990f21efe0a5837e90f30d9c1b588790f7e0dfc0a4814106fa0db4126884090f30e0409f837e925318544d3857111ea0dac494858710f220b42f288bf126a206c44a886513a6155c2b7858510ee275c2f188bd126623ac4a1867d0d22219c45b88130f2e0ddc4b0871f120e205c4f6867b102a1a3449086a9129a200447e89190d1222d433a88a3109e253c43049cd90c6274a432c85110c927661b98615134e15c447a836b1252161c43c882d0bca22fc49a881b112a214443189d30aae15bc2c2887713ae178c45e893311d6250c4ec8867116e204c3418797120e205c4f6867b102a1a3449086a9129a200448c88b5114621844e684d309a206e40db8922929f253c4e647bf8f7e1eac1bf835706fa05140a1836d06b60dda3d5c37f0f56027c04d836d06d6093409f83808f570dfc0a0837f0f561efc1b383db06fa027c421c36d0482210a3d5c37f0f56027c1b647ab907a1eac42283650f7e0dfc44c898f13920df412083670436027c421498f86c21ed402e898f04360d9a44cc37f1132093404d836a913304fc1c0484586fe211404f836c908b0d9c42287bf04360dfc44c837d04820524421489982820dfa422c37f108a051c1bb48458f560d843df8373052e086c1bf8365108a226400b835f07a620e40a9814106fa0c1415c87c6908b1efc1b9829704360dfc3d58361107a2114469884d02820df41828327130604fc1a58380908b1efc10d837f0f560d84422824102820df23dfc7bf07760db44ea89b506fe04fc0a0838106fa0904421824d01360daa3dfc7ab06c21efc3da805d06da27541bf813f02820e041be824111c6026c1b5488586da094411d89948f7f1efc1bb814706fd1efe3df8365107a0dfc0a48147027e05041e6836d13aa0e041be8241110a256447d811106e6026c1b5824d139e0d9a4acc77906ca20f41be8885070225844ea888106da09043b7871f0c8e23343d5836113a21d6c25c856712b2236445087e312020cc42f7882f06e61a1400f87b912e2234c4638039007603ac03a88a50f46202c4f188b1033613b41af890d121617643d283670b22239c4a480290ff520be1c0833106da09041b2883d110a2754181809b06d60934421838106d609343d58361105e207c05083670f2a1eb44088345113a26341af819b123a224c3ec897b11d2223c4dc49598f560d84417876f13aa220442c877911be0e044b0837d06da090438f86470ace0d9446689a70ae223d425c89d110a21d6c41e822d04560ca42ec886701360dac30a824d11c6256442181cf03ba13b443189d30aae15bc2c48879105a17944a388130fa20dcc342801f12e2234c46380eb00f602443d185ef139a22fc430893506ce1644451881b1252084c4968907116a22544eb881712321e5c2f189ed129a22f4490893311d6250c33e867b0d22205449887a50eaa1d4c493889d064207d44de835e8fa30e0404d836b049a0df4194822b06ca20f4442824110a61f443de89970f5a0d9a3e8c7d10702224c3b7888110b21de446f809b0c2a08b42ec856706ca23344d3857111ea1eac25c836113a22144276886313a6155c2b7858910f220b42f2837d06520dac41e88850482214c4d8858510ee275c2f1893f126a206c44a8867128e204c0ee81cf049a08ac46a882f12c21c7c3ad83b506ce16443ee89df139e1eb410987f1068a0cec4cb89251316276c174883506ea1abc3cc84d112c62734419886113220a24143869b128224c43d28753113a0c841af891b12ea25ac03d8899118d1e661b38213110a0d8402981b90f32240c4b9803f12ce226400b880c906b1eac1b0883d106a258c4198991051a269241ac80906ce1eac1b0883d106a06e4403890312e600fc4b38899002e256c1af826b02a60b644c882db13420c5a4edc21313b625ec447827f04fa0a040948973023e) (ReplayFast.packedGroup 6 0x23244cd835f03ce27a41bb8363122a1f3c419896d05a2238444b897d06b222441bf8881046a1f0c46787f102820cc44c189c511020dfc10d89b5042a20b44f48377122a25f41ac8363112e1f3c41988e113360d7c0f382350f86233c1b2896d05a222443f883311326052443288e306d6224c45d821913c205044c187e512e6268c1b4803f11ca23bc4768375023626bc3e48809115a0dcc00f88c4933724543e7883312da22b447089e906ee0dfc45d837502360d8c10a8365105a22044be8359112e086c4da8017133623c4445885306e604443dc89ad00d621aa445c91506fe27a41bb888112fa0d644644853922a1f3c419896d115a27a41bb88bb06fe0dd408d89b5042a086c416889712fa0d64440836311c2266c47882d1112205240a089a310a60da4445889d046a1ec43e181290fe20cc44c9499b935e1f0c093899b12a520ce1bf89150f9e27a41bb88bb06ea046c1b18215105a22044be8359112e26d44198171040e0d7c42e832b065225e445688c9046a279c1b989cb135e08a41108369113a050440888409397086c48a87cf13d20ddc45d837f06ea046c419836302e20d7c10a8365105a225c4be8207110221741958979115a279c341837306520d6444888c9046a272c0358805040a15f42c888290ace13ac0e184d3109627344138587125a179c44385d90bc624fc49e816d0d62258438f875b042608644da889f027e003c42c883f02920504432886911ee191c4d188e304aa24c4430881306d217bc30b890f0ade233444e893510ae26cc4e3881b1221279e4f38374939720b410a8365002e27a41bb888112fa0d6444b89b50f72272c4c3837311f6214c4c2883b0fe20da4114886f113925e6440837706b225e44c482e1135620dc3e1836b013208d242ec7cf13d20ddc4be8359112e20b410a89b5045e21744cd47cf86fe1f3c09f83808f9f27a41bb897d06b2225c48a821506ca086c4da87cf111e22c443c83cd06c604a443d81930332061c4c3835f104626ac03588ad10d623c2458c88113d20ddc4be8359112e24544c98331116221e41b148b1912222c23e7c91513d20ddc4be8359112e1f3c0c3887906c525f61be814106fd27a60a3837e934708fc4d148979102225c1be814106fd225e44b8377028e0dfa44bc915112e27a44be887f06ea22141b4821506ca0444416801f109a25bc15c82ad11a2237c426836311761f3441e88b106be25a440580b30ff925be48a888f01b20ddc1ac88df12dd2216442814906fd25be1b1817712dd221648a8885070204fc1bf487f93d225f410a8365022220b4426891511be21fc1bb82b9055a1fcc3e6835e90ff051c1bf497d92fa051c1bf497d905a26d410a89e912fa0d7c43f837d11be0d8c0b8891506ee0ab445c836b01320dfa4b7c37706c60b4c4b7487f82820dfa4f4c37313d20ae41be814106fd1f361b181930f9922161aa888493d30ddc0a3837e8f9b0d8c0f381710f9a08d244bc89706ee051c1bf4897905a069c0d4884d122a08541b289b5057e0aec1be8373021a225c4f488df06c622ec1ba87f310fe0d7c05888f8905b24541b088df06c620b44ae896513820ddc15d837301a60dd40c588ba93830d84416895d12ca237c1b1891501b203541b9837507aa0ac415b81770316270446d495d848a1f524b2c8df06c60d8448a818b06fe25941ba88bb028e0dda4b2c8df06c60d840c5837f122a25944ae87b3105a084c06a80d306ee0dcc4af82d10f7e22ac3e987c51382232c444813f0701257e416888f122a1efc4af482d905a0df40a0837e905b20b41b082450fee237c1b18915042a0d9410d89b50f7e275c3d387a906fe046c0a38149028204fc1bb88ed07020afc3ff87bb112a2574448895706d20dac039808d111a1e6c094488d8f7e091447d885d111a279419588211331275e1bf89d70f7e20b44d48361048a1fdc46f8363122a084c08d81470292050409f8377132a23b41c082bf0ffe1eec44a825512ba1ecc441883302e2232c1af888905c60dcc4bc88ad0fbd220e1b58369122a0d84122882d042a0d941bb82bf1106237c1b1838112ba1ffc3fb89a9136a25b447088ad05a21f043ed88cf101227940cf87d711f60a044c389e911de23161b989b5042a0da447d89870436046c1b288c511ae1ebc03b8849026a20ac4cf879d015a02bc47f479d8f3a229a4ebc7bf06c2091448a837f027e23241c0482d86c2237c0c583629353237c1b18361122a062c45d89a906ed1fde1ba88df06c61fdc1698377028e0dfa3fbc8df06c60dd40bb87f706c126a60a3837e911708544da81e711160d7c408889c930b0cc41578984922b097c46f836304ba096c432837e910309043ea48ed86da23b4432c7bf06da26540ea88648fab0dfc0a0837c912b093444a47d38fa61f544ae4953846a254c1b247f386e6006c05787f290b321643df8880905320a448a4827904e15c2430c8611351245648a882c925b24b44eb47e5911e1f9244ac89506d922ae06a88aa939708544e548ff93d201ba446c7bf111926763df899c912b07444ca481b90362252410c19d0fe123de47b882111fd237e1bf809f11be05041bf48df91be210c1bf836d06fa09143df814706ee07644ca824d01360daa46fc37f01420d841b3836d0f7e267446f887906fe08541b289b50f7e05040a3837d06ee)) (q (ReplayFast.packedGroup 1 0x5241b683670faa24540a4837e922b24541bb888111be22a44ce8362922b051c1bf48df91be0e0409f837e91bf237c1bf891513d20ddc440897d06b2) (ReplayFast.packedGroup 0 0x6fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000102000000000000200020000000000002100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000102000000000000200020000000000002100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000102000000000000200020000000000002100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 61, 113, 129, 181, 188, 252] 0x1000000000000000102000000000000200020000000000002100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)

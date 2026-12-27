import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021f43a86d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x15e23c1780f)) (.fork (leaf 0x1e22c454891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e47a879)) (.fork (leaf 0x16e27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121892)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23bc748d1)) (.fork (leaf 0x15224444885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca13422805) (leaf 0xb4561234)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12781e)) (leaf 0x1f23846c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x130830))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x19a31446885)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd75a7248)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a626c4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbed7623a)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x60040)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xed5d3254)) (leaf 0x1c237c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 4 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 17 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x105103) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xa213424845)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xd2d9e244)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19626c4788b) (leaf 0x10f617268))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xba56d2d8)) (leaf 0x1121bd))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe75c738c)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3105209411021441004) (leaf 0x106605408))) (.fork (.fork (leaf 0x18220420831) (leaf 0x2023e4788e9)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xdcdb2362)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1aa2644a885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc4d82302)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15628c4582b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd3b8)) (leaf 0x1c2364688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 2 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 9 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 15 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [81, 69, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x15229c14827)) (.fork (leaf 0x1762d459833) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42482))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x122894)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11b886)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16a2a452825) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x128820)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x12621441803) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2cc53897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdadae24a)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225449885) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc1d7c23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x7c078)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf05d93b0)) (leaf 0x1c237c6e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 2 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 5 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 18 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10ea1b)) (.fork (leaf 0x17626c4988b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd4da2342)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422444788d) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbc571238)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x42004)) (.fork (leaf 0x16e29c43827) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0xea5cd252)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x12e23c43883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb155b2b4)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1822844c821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13225c49817) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x120890)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5a09406805)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10817b) (leaf 0xf4de2258)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 10 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 19 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fa2043e86d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xce595242)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1922a444885) (leaf 0x10be10266))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb5d642c6)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229451885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e)) (leaf 0x1ba36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x12622c42883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744a81d) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd95ab248)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11662526c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc0d7a2f2)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x6604c)) (.fork (leaf 0x1d22a452829) (leaf 0x1478de))) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x12b826)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x1f23c474869)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd3da0246)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbb56f238)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2a453827) (leaf 0x144858))) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x1298a2)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11e22443883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x119802)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1422744c821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12689c)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1111f7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc758730c)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5209404805)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f23a473869)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf21d41c835)) (.fork (leaf 0x1762dc59833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd1d9c244)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23a4688b1)) (.fork (leaf 0x19623c4688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb85692d0)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xe65c5250)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18a25442883) (leaf 0x105603404))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23b4688cd)) (.fork (leaf 0x17e2dc53897) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x14227c4b88f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdbdb035e)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc3d8023c)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x670ae13c24045086)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xf15db3b4)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 18 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021fc3e841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1021fc3e87b)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd65a5246)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10714b) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x5602c)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21d434839) (leaf 0x12a8a4)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x2023c4778ed)) (.fork (leaf 0x13222443885) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca12422805) (leaf 0xb355f2bc)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629451883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xe05b924c)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023e47b879)) (.fork (leaf 0x1ae2644b887) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcad8e240)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0xf5de4258)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 10 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 13 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 19 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1d239c718a7)) (.fork (leaf 0x1fa2043e875) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1a624c29813)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23d474879)) (.fork (leaf 0x16e27c4b817) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xcd593242)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x19226444885) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xe1dbc24e)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1d638c658ab)) (.fork (leaf 0x12621c42883) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1422744c895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd85a9248)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x10e1f5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbfd7823a)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc3)) (.fork (leaf 0x1622a452829) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0xee5d5254)) (leaf 0x1c237c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 17 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1f23c4748c9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf21a42c849)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3ec758db)) (.fork (leaf 0x13a26c4981b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x123816)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11c888)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe7dc838e)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x2023fc788ef)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1822844e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdd5b3364)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc6585308)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2a04c02803)) (.fork (leaf 0x1762ac4582b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x12c8a8)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 15 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 6 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1422644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd0d9a244)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e23b4688b1)) (.fork (leaf 0x13623c4688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xb7d68236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ca2d452885) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe5dc4250)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ee2dc59897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xdb5af35c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7f07e)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x148860))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf0dda3b2)) (leaf 0x1c237c6c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 12 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 18 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x17626c4981b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4246)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d45a875)) (.fork (leaf 0x1622844888f) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x4e01c)) (.fork (leaf 0x1622a4538a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xeb5cf252)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x18e23c43883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xb255d2b8)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xdfdb824c)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc9d8c240)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd212414809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0xf55e3258)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 7 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 19 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c628c31823)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x115197) (leaf 0x124641274))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xcf597242)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1922a44c889) (leaf 0x10c611420))) (.fork (.fork (leaf 0xae12423807) (leaf 0xb6d662ca)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x11621441803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2dc59897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12581a)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x73)) (.fork (leaf 0x1d22a444829) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xefdd8256)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 1 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1e23a464869)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd45a1340)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x11218d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbbd70238)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023e478881)) (.fork (leaf 0x16e29c51827) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xe95cb252)) (leaf 0x1fa3846e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1e23bc6786f)) (.fork (leaf 0x14e23c44887) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xb0559232)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c22844c891) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdedb624c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1141f7)) (.fork (leaf 0x13225c49887) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc8589310)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11221404805)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b866))) (.fork (.fork (leaf 0x10317b) (leaf 0xf45e1258)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 10 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 19 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1021e420839)) (.fork (leaf 0x17a2d4598a5) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22844c895) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d244)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb956b2d4)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023fc788e1)) (.fork (leaf 0x15229c51827) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe6dc638a)) (leaf 0x1fa3846e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x18a29444885) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4708d1)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdc5b1360)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2644a815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xc458123c)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762ac5188b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0xf1ddc3b6)) (leaf 0x1c2374688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 12 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 5 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 18 6 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f43c841) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x13225444885)) (.fork (leaf 0x1ea2d44a835) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1422744d895) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x124818)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1a625449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11d88a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x5b036)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21d42c839) (leaf 0xecdd2254)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23bc768b1)) (.fork (leaf 0x15226444887) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11a884)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62cc538a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xe0dba24c)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16e2644b817) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcbd90240)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x12223c0880f)) (.fork (leaf 0x1e2304588a9) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x12d82a)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 13 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021f43a85d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1e22c454831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16e25c49817) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xccd92242)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1e23bc748b1)) (.fork (leaf 0x15226444885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xb45612c0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12789e)) (leaf 0x1c23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x108181) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x16a2944a885)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd7da8248)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbf57723a)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x43)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0xeddd4254)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 8 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 63 0 3 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x19231c24847)) (.fork (leaf 0x17a2d459835) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d893) (leaf 0x128649490))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xd2d9e33a)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x19a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11c808)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e2a453887) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xe7dc8250)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3105208c11021441004) (leaf 0x106e06262))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023f4788ed)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c22844f899) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x13225442815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc5d84306)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1201c02803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c828)) (leaf 0x400708de1b836068060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 6 2 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x820e418829)) (.fork (leaf 0x16a2cc51893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1b22644b895) (leaf 0x125643274))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd0599244)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x2023c4768b1)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xb7567236)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ca2a452885) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe55c3250)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x14621441803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x17a2744681d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xdb5af24a)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc257d23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x7e07c)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf0dda256)) (leaf 0x1c237c6c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 9 2 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1ce38c33863)) (.fork (leaf 0x17a2d44a835) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1141fb)) (.fork (leaf 0x13624c4581b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd55a3344)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4c018)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xeadce252)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x14e23c43883) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc958b240)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e21c07807)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x10a17b) (leaf 0xf4de23c2)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [73, 69, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 10 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 60 0 4 (by decide)),(prev h 19 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfa1d43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d459833) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xced96242)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c4768e9)) (.fork (leaf 0x15226448889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb65652c8)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a29451885) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14622c42883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x10613f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x2023f45e87d)) (.fork (leaf 0x17a2844e81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd9dac248)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc157b2f4)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x78070)) (.fork (leaf 0x1622a444829) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x12b8a6)) (leaf 0x1c237c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17a2d452895) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62744d81b) (leaf 0x12964b494))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd45a1246)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xbb56f2dc)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e4788c1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xe8dca252)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x12e23c44887) (leaf 0x132834))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x119882)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c22844e821) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xde5b524c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x112a23)) (.fork (leaf 0x13e2644b893) (leaf 0x11de34466))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc7d8830e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x9211404805)) (.fork (leaf 0x1131ab) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf3de03be)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 3 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 2 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x820fc1c837)) (.fork (leaf 0x1762cc51893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422644a889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x13623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8d6a2d2)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15229c51887) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0xe6dc6250)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23bc758af)) (.fork (leaf 0x14a23444885) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1be2844f88f) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xd219424829) (leaf 0xdc5b124a)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc3d802fe)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0xf1ddc256)) (leaf 0x1c23746c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021fc3c841) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd65a5348)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11d80a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x5a034)) (.fork (leaf 0x1622a453889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xec5d1254)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23bc768d1)) (.fork (leaf 0x15222443885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x11a804)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xcb58f240)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0xf5de43c6)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 19 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1021f43685d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e25c43817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcdd94242)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x13222442809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb55632c4)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xe25bd24e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14621c42883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1c236450899)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd8daa248)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1141f5)) (.fork (leaf 0x1a626c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc057923a)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x64048)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1f22043c839) (leaf 0xeedd63aa)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 4 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x123896)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a2344280d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbad6e238)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x2023f478881)) (.fork (leaf 0x16e2a453827) (leaf 0x146685286))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x129822)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x107607262))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12681c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10d1f7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11d633270))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc6d8630a)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 6 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc59893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b22844c897) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd159b244)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2023c4748d1)) (.fork (leaf 0x15623c4688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb8569236)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe5dc4386)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x12a23442883) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1e23a4688c9)) (.fork (leaf 0x16e2cc4b837) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fa3b46e8bd)) (.fork (leaf 0x14227c4d88f) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdbdb024a)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13a2644a885) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213424811) (leaf 0xc357f2fc)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf15db256)) (leaf 0x1c237c688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 15 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 126 [118, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021fc3e879) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1021f43c875)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xd5da4346)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a22844888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x54028)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x12a824)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x14e25c47887) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xb2d5e2ba)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0xdfdb836e)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e2644b887) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xca58d240)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x11e22c0780b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0xf55e33c4)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 10 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 13 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 7 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 19 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x720dc14827)) (.fork (leaf 0x1762d459893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1422644b895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x122814)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11b806)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14624c42883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x17e2dc59837) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x17a2744a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12589a)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11e88c)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf3)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf05d9256)) (leaf 0x1c237c6e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 18 3 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1e23a454869)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b634c2d853)) (.fork (leaf 0x17a2d452835) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x17627c4d81b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xd4da2246)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3e47a875)) (.fork (leaf 0x11318d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbbd702de)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4708c1)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xe9dcc252)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x18e23c44887) (leaf 0x108609264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2f45d89b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c230450899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdedb636a)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1161f7)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x120810)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3a05406805)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x104a07) (leaf 0xf45e13c0)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 16 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(prev h 19 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1021fc2083f)) (.fork (leaf 0x17a2d459895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x15626c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xb9d6c2d6)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x143856))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xe75c7250)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3105209411822042804) (leaf 0x106605262))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f4708dd)) (.fork (leaf 0x1ee2dc53897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xdcdb224a)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2644a885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc4581300)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762ac5182b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0xf25dd256)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 2 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 18 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2022043e841) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x15229444885)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda19431845) (leaf 0x124898)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe57523a)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x5d03a)) (.fork (leaf 0x1622a453829) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0xecdd23a2)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xb3d60234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe0dba372)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2644b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x121812)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1822c454831) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x12d8aa)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(prev h 17 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 13 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404c57c5047a086411c574504da07e4132821d03f20862b5a81fd03f207a2b0a81fd03f201e40ec5568aaf15462a9454a8a8114f627b453e504da09a410c823904b1cfe404c5b28b3d16922d8c5a78b4d15ae2ba457c8b09163e2cdc58c8b1b161e2c445838af715ce2b545668acf019215144da504ba09639fc585504ba096404c57d504ba08e412c5755047a086411c56d5043a08640f45625043a07e410c559503fa01e40fc54b500f951e403c548504da09a2cf45a5504da09a411c8258e7f202640f481f8b3916762c945939041158a2b6c5758afb16162c7458f8b1116122be45748ad7158639dc54b8aad154a14444d94e77951e39dc5485041a08640fc5588ab3154a2a5c7938a90a09b413473f90132096411c81e9043207e40ec5908b23161e2c2c57d8aeb15b22b6c5668ac515622acc5518a99004e29ec5405047a07a411c563503d9576404455e504d9cfe41345864e7f95fe406c580504da026413457e501395de404c578504da0964134576504ba096411c56e8adf159a2b1c55d8e7f15794136826904b15c14136826903d159541368269041157141368269045154141368269049151941367368e6b14f1412e81e9047159140f6820903d156d41068229041153d41168249045151541267358e6914ed411e81e9043156940f6820903d153941068229041151141167348e6714e9410e81e903f153540f6820903d150d41067338e6514e540fe81e903b150940f67328e6314e140ee7318e6114dd40de81b8e22a073388481bc9cd1c3d40ae8158d06a06b40ac6825033a056340a818d02b1a0140be8158cfea05b33f4815c9c319f540a60048a350015409e0048a33001540960048a310015408e0028a2f000d40860028a2d000d407e0028a2b000d40760048a0d0015406e0028a05000d40660008a030005405e0008a010005405600089ff0005404e00089fd0005404600089f70005403e00089f3000540364e789c513c1402e4e689c313bd40264e289cf13b9401e4e189cd13b54016422800aa007210c00550019082002a7ffc83f00153ff641e800a9ff720ec0054ff99072002a7fbc83700153fd641a800a9fe720cc0054ff1901e002a7f7c80d00153fb6405800a9fd720240054fe9900e002a7f3c80500153f96401800a9fc720040054fe18ffa002a7efc7fb00153f763fc800a9fb71fdc0054fd98fea002a7ebc7f300153f563f8800a9fa7002c3f780089fa3002c3f680089f9f002c3f580089f9b002c3f480089f97002c3f380089f93002c3f280089f8f1e5c0034fc58f2a001a7e1c793000d3f063c880069f7f1e3c0034fbd8f1a001a7ddc78b000d3ee63c480069f6f1e1c0034fb58ec2001a7d9c75f000d3ec63ae80069f5f1d6c0034fad8eb2001a7d5c757000d3ea63a980069f4f1d440034fa58e9e001a7d1c74d000d3e863a580069f3f1d240034f9d8e8e001a7cdc0070e8a00127ccc0070e8600127cbc0070e8200127cac0070e7e00127c9c0070e7a00127c8c0070e7600127c7c72500053e3639180029f171c840014f898bee000a7c3c5f500053e162f980029f0717c40014f818bde000a7bfc5ed00053df62c1800a9ef716040054f798afe002a7bbc57d00153dd62bd800a9ee715e40054f718aee002a7b7c57500153db62b9800a9ed715840014f698abe000a7b3c55d00053d962ad80029ec715640014f618aae000a7afc4cb000d3d7626480069eb7131c0034f59898a001a7abc4c3000d3d5626080069ea712fc0034f51897a001a7a7c4bb000d3d3625c80069e9712dc0014f49896a000a7a3c4b300053d1625880029e8712840014f41893e000a79fc49d00053cf624d80029e7712640014f39892e000a79bc49500053cd624980029e6711dc0014f3188ea000a797c47300053cb623880029e5711bc0014f2988da000a793c46b00053c9623480029e470dac0044f2186d2002278fc36700113c761b280089e370d8c0044f1986c2002278bc34d00113c561a580089e270d240044f11868e0022787c34500113c361a180089e170cfc0044f09867a0022783c33b00113c1619c80089e07002419b800a9e03002419a800a9dff0024199800a9dfb0c4c0024efb8622001277cc30f00093bde18680049deb0c2c0024ef386120012778c30700093bbe18280049ddb0bec0024eeb85f20012774c2f700093b9e17a80049dcb0bcc0024ee385e20012770c2ef00093b7e17680049dbb0ba40024edb85ce001276cc2e500093b5e17180049dab001417080069da7001416f80069da3001416e80069d9f001416d80069d9b0b440004ecb859e0002764c2cd00013b1e16580009d8b0b240004ec3858e0002760c18100013afe0bf80009d7b05f40004ebb82f6000275cc10100113ade07f80089d6b03f40044eb381f60022758c0f900113abe07b80089d5b03d40044eab81d60002754c0e900013a9e07380009d4b03940004ea381160012750c08900093a7e04380049d3b02140024e9b8106001274cc08100093a5e03f80009d2b000403e80029d27000403d80029d23000403c80029d1f000403b80029d1b000403a80029d17018c0004e8980c20002743c05f00013a1602e80009d07016c0004e8180b2000273fc057000139f602a80009cf7014c0004e798082000273bc03f000139d601e80009ce700ec0004e718072) (ReplayFast.packedGroup 6 0x459e1af882f136d459648689d0a2c7272c2e1858f0b0e458644e889b1fd23fcc806515f8f8240228aec1870bfe26da8adc9bb115a190a8acc8ab0f5e1d527c3c9d5131626247c38f8f13b1455e7da84fb1f6226f411c915593122752844c605137e08c4844515393761a543028644a2a3415c26f84d91fc703648a7c069136144464858a67120d45264cd877f1219452e1c18410a28740944279142a26727544c28fc1131544fe118822b227e44ca896cf1320153eb630189caa2871b7c3ff513f93aa264445689bd119e272c40d89110efe26ca899c233045608c4899913f228626dc7d6882713953eb64ea89bd119e26dc87c89911f5a4034489898b10ae272a7d6c9d5132222b44de88cf122226dc2d28fad0cd218244ea89910ede44b28a1c9d5132222b44de88cf2286452c48a9149201a444440c835d12221de44e35111a28627548a589152292403410089bd222218248a78fe2a28322744e54fe393aa264445689bd119e40247d689111fc63f9c8a089849f5b27544de8fad1f56198c7f58984a29f26f44ea914b122a450c8a4900d132222b4467876f122220444e5514d81e615a44da511193aa22b44de88cf0cd216942d98141027644444f4914d1361452610089d5132222b44de88cf21f2181c89c86690cce3db48a4914f028204ec4f4914d1361453e1af835d1222271c7d687732011452e8a189d5132222b44de88cf1316452c80690f90c0e44e43348f6d229e0d7c1ae89110ef2271a8a7c201028204ec4f489b1229b26e408589b309be19028a5c85f1395452627789b2a28f3ec48a2cf4d2011450e4ea8991137a233c489898b10ae272a8a0c9bd0cd2198c30491379f62402289fd13f030a26e289fc9d5132222b44de88cf136e43e489f9137201a24444e5885f0c0622743e98984a27f2754489898b10ae272a899c9d5132222b44de88cf2266243289ec6071eea19a289dc7bb201144e64de86070b5a19a289bd0f9102e403289ad0090c1213bc33351338efe26ca898d0f9225f1694806512da0121eec895c915131144a623289b0a24f235c46889bd07462752892c9cb105a1ccc44d5123891a173a890c9d3115a259288fc385071a44764b289d2a23726e408e816ea2330f7c49589d4a22f26e40ba91158292444e0a7900aa22304444dc510f82560d4c0a0510d937203241048176a21726fc490853b0d0d44264da87ad0f4e0374883c071139144164e98849123e259a881c43313a944062f3814b201a409c80550ff9396217c40888a2a1fb07244dd50fb8862275287cc9bd0b32181c33450f78e661ce44e382ff051643b287ac377137143ce399906705fe271a878c9bb0b1a137c31f50ef93a22434530890aa1db0a9c4e350eb916a0e444dd50e99cbe39ba873ce5d1cdd415682a8d7ea1cb41546be50e3a0aa35ea870d0551af139de73b8c3ea1bf39dc61e50dd9cee30ea86dce771871436673b8c36a1af39dc61a504da09a2f1a824d049176543568248bb0a1a741245d750d1a0922eb2867d049175541068208b8ca19b41045c550cba0822e22864d041170d431e8208b84a097412c5bd50c5a0962de2823d04716b9430e8238b5aa087410c59850c1a0862cba82cd059162942fe82c8b129cff39fc58250bd9cfe2c0a809d01315e942ee8098af2a07f40fc5725053a0a62b4a85cd05315a140f681e8ac0a16f40f455f500fa01e2a5285ad00f152540ee81d8a82a16740ec54050b19cc229b2857c9cf125d42b64e788e4a157273c47150a9939e2382853c9cf118542964e788c0a147271437350a1938a1b9284fc9cd07d542764e182b6a13727340d150999386007a84bc9c3003942567d1879b2011424e0e689baa12326c401689e3005d423e241848f211b00dc4d8508b872e26f2844c9bf07ba05240d08224a10f1814308908583d626f2841c9bb047208c44de89bf0c0a1a4c32150819f123e044e588a3109a212483a507f845607aa83ec8ad121d41ee4e58733113941e60a189b6a0ef208c48750758b2e1684806507390a6228a838c9d1115a241a837c9d120db233c484506b84ce2702834c59d0b524032833c9c70e621ce44e48273053941960fe81fb136627444db877f104e241a831c8ad115e0722830c69720bf245c4b0505d90a626e4085905b830a05ba82acd75203235da73bcc31202e30ca825d04716c2412c73b5047a086411c82a504ba08e412c59b5043a0b2410c58b5047a086411c58d5059961e2c4482bd057136a13744d95057813226c427189b2a0ab2ccc59e8b46a087410c73f8b06a087410c8098af6a08740fc8218ae6a07f414c81f8ad4a0a72b34567904fa09e26d425389b100de26e2827c07313714136824904d176941265d3901d175141368259047167a41345a48b35166e2c9c58c8b110a1e26ca826d041209a40fc8219013208e39fc5d18b3d174a2e348288b7916be412456a8ae7209e2bdc5838b1aa0a32e445b38a0b16d1413e81f9043202639fc5c88b5f16c22d345a78b471666412456a8ae715ee2c1c58b8b0f1622030429e89b4a0932d3c5a68b91159a2b3c061853f13694136820904d171d41065c0901517054136826904720962df45bf8b6716d2410458c8b371cee2d7c822cb4d14122d3a73bcb3d169141065b48b67161e281c588504ba08e412c58f5047a08e39fc5845047a08e)) (q (ReplayFast.packedGroup 6 0x46946de53119bca40946f3530f9bee272c8b38df4a61b37f48148dfea5c34b844df930d13a6390488c8e3ea61b38fc72092e12617248c4df52e19c8248dc71f53099c4a4c244e892e113a645cc71353099c4a389c97088af13a54b8e7168e2f25c64ba691489d4a5c74b8c97489d0a60f134480452d980e24b62978d0eb25e14c164e5882511494c0e01989ef00614c062d889d8a5ff342436b8d0aa5fb347468f86f10dde276297dc013001a275a97cc8cf22c94bde2698642a5eb199c4de52f3937e14d430791aaa5e3254c20852ef84ca2702976d02320114bae305819d13794ba671683991c5d4b9e32389baa5cb394472a52e39c5a449c71752e19c4a43ac71352df844a26fa96ecea1200d4b6e29089b2a5b30dd40b952d78522275a96ac9b702160e3c92f81409fc7190c322905714863f8a969c1210256402a968d27b259f292445252cd86e2402a965c20104c54b264de88f50a2e199a963c9cb104e4a72956d2ad13a94b164dc811500d205da961cb2509fa2c9a960cbb702322ee295fc17713f605d295ec0bf06620fca95dcbc90b4e2f2a95cc5a313b149c64dc927102e94ade4e5916725394ad64e4871914aa1c5a959c45f13614ac682b8095136626c4957c4f708f21482956c8cf25354aae4ea922925354aa641389b6a54b07ec95252a792ce274a952c9b703fa209c4e852a391e64a6a950c29f13d643b28b3c82922ce274294fd03d20a54a7645189caa50f26d40349286a537262c4ea5299853605128acc6dd22b1492e4dd818d03e2492a94bc9bb021607c493552959a121b8468552939a3a347c144829513ad48fe91f89caa5034a0493b5291936a47fc06e809b24c54a3e27784fb20114a36467898ea517413c0389276a51301ac943c09523fd4a164c689d4a50723348b2515d831645744e052819392290438f527f8bce05444df527d93aa261c528898ca4f7227c4e5527992c2274a93bc719139149464c389d4a4ab49549285275871a0e14939c96313a549c64dc89f102e549be33489bca4db177c4dc818502e949ae0e589baa4d301a4084816ea4cf43ac1dd9110a4cb26dc24688310b9d498e05680b3200d49864df82211d42089292fc127023e402a92ec41513a5496e0c6819d0c8d49664dd818d0395495e37d870513b1495612186a7137d494e12082451382494635589bca49f01c406c524d8ed21dd4804519981724664803524b8216424a914d22911be26f2924c3751371491e4da806b01b549164de819d03d5490e398873924830af44e4523f9146295c44f51098f56442291ec131201548ee1c0827922d948e687a8375241a226a8ebd1d7137948de91b83e913a948de48c892b13a60f944df5233a466274a91ac9d3122648ce4248964a46327444139127121d46be13c8281138e272441591aea45f0afc4e45113a2260892916d07d13d64232915c90f13a148a689383a113a141f64d88e991d3e00ba76ec0e113693b6e4e492270e66271c13982bd1de20b0a907ca591392489c4d8827f241e0b0c18c8edb1dba3c8c4e9802f0e66212475b89c7201a409c83e916d2015489e39a82d9138d489674c8e9f211e26ca911c9bd243618440ce89bea443241c4e8521f9056209c4e382ff13a148768f891dd2205486e0f489bca0fb2744465907ca43320bc4139217879e274290ac6050c16484e11189bea42321444e5514ba296274a82dc9b9021a416a907c9c904fe0af2906c7311391482e4db8115023226c4904c4830b9d43ae1c390eb13a1481e4dc89b501ba08240b9520584e60af2901c9b902de05dc7588f1b201548064e88825120d47fe06c89b4a3fb26f430286b30cd147ee11c822b047627544df8917131541f683e89d0a3f3275448b86a5132e262a8fbc2d9133a22728fac29d138d47ce21e8262a3e3217c42b900ca3df079c4de51ed90e221cc80651eb846209a2897c599225d47a64e98385082d479e4e983850831479636a845ea3c7274c21c83dd083228a420b51e18872477e1188266a3bb219442e900ca3b704442c889b6a3b3090411891ab23af18144df51d5827626da898c9bd226219a28e9c1e5137947464e8899920dd41b64e8899b20d9473e20d89d2a38f471c6d151c5a38a37c28e6d1c71b49472e8e38da6a39347146f951c79b3e40846d051c59bda409c6f751c3847226f411c8231048226fc3028666a2ef45dc6db51c1a2ee36e28dfd1771b7546f645688af237707144dd51b987b610528d4c9b5235240242918554a36f26dc0c29078a36b10e421f906f13a946ce8109006a36340941a051af93961cbc42891ad8bfa226a8d5c687137d46a626a84e72011469e0f689bca34b1edc3da89d3064227228d1d01f07060baa8d0c9bb070a07128cfc7390e660a944e3519d874a06928cdc13d136d466629480bb137d465e45688b5232b10444e951938546271a8c8c535231f14ec804518d8542271a8c5c6a30d9d462687789071fca206c8064edf93aa3b7c7718430a30f105c4e95185915a22d48c1c41313a5426e4df89bd0c32426a8c0c5a7025a26f28bfc14f06de05c28bec9b902ee083c849517b8f3a1e948045179937607cc0c69092a2ef36cc8118db4a2eb26dc24185890bb145ce1c69171917a26ea8b7c6911372053c4df51018bbe44028b6c357068145ae4dc8f191e4205d28b4c18d039d) (q (ReplayFast.packedGroup 6 0x89c4df54a7844226faa52d01d0205528e21689d4a9431a2c4df5017a02e17e2a4fc8a51395527634089bea9371a0c4df54998d0a26faa4bc2c3139152560b889b8a9270a7c4e35491879a2742a47c98513a952364c189d4a91700cc4d85489805e26c2a43c141136d521609f89b6a90704e44db54818cc626f2a3fc90913a151f634489bea8f719044dd54798cd626f2a3bc669137951d633289bca8e719144dd54718c8626eaa37c95d13a551b680c8726a8d71c744e45469a0461e62a33d029108d519680e8584a8c7406c2665015a02a03b2a30d02105f9517e21789d4a8bb087c4df545b886a2752a2cc71b1391515e38f89c8a8ab40943ff545392be274aa28c1c7137542a689390a8a15b449c856544f82ea26e2a26c1771371512e0b789b8a89309ac4e0544784d22702a22c5d7136d510e1eb89d0a8830f444e8543f87aa2742888d11113a150f613189c0a877099c4e054398832274aa1bc5d1136d50d62ec89b6a867173c4db54318ba626daa17c467136150b606e89b4a85718fc4dd54298baa26daa13c0df1369509616089c8a847407c1755421858a2722855d1272155507e06d89b4a83b00d44d8541b805a26c2a0cc8a11395505e37a89c6a82b1bcc4e353659ffe4d92880c1532201504e0c98619137950464df8f751eee1a22a07d1751365503608a816ea81726e49b4816f029e0524783900aa81349e44b887e2a70306149c05407890e26caa02c9d11162206c915540390c22762a00c71513914ffe21c843d13aa27449fec8cb1211446691b9119137d3cbe4e989a1115a2572792cf251e5e17529a7c9cb133a226c9a7889ea7f7407c3aa53f9845608e44df891713a94fde433886913b14fd64e587331056226a9f9c9d108760e5c9c653659fd64d92974c9b7225e175a893d12725d14fc6813834ea09b41345ef500fa01e2aaa9f7d00f1551495692a8c44a7db495462353eba4aa31229f4cc9f19454f9e64f8ca4a7cb327c65053e3998e332a9f0ccc719994f7e6638cc8a62f4c5c66d53dda62e33729edd31719b14c4e9898d98a62b4c546e05311a62237a2987d30f1bf14c369868e00a6134c2471452e3a5c638c2970d2e11c854f6692a8c4aa7af495462653d5993e329a9e9cc9f19514f4664f8caaa79f331c66753cd998e33429e5ccc719a54f2698b8cdea78f4c5c67053c5a626366a9e1d3131b394f0698a8dc2a77f4c546e253bda62237aa9ddd30f1bf54ee69868e02a76f495462753b5a62e338a9d9d2e11c8941268248bc4a7634c2471553afa5c638ca9d6d04d17c1448e89189b6a7570d4c0938140a24f0e6489389d0a75327443bf890ca74f0de41be900aa74b413c0388069139226c436a87a70e29441e4dc885310a2441c0b853a39372214c428910702dd4e86225844713b14e7e4dc807106ea05ba9ced26304454e6e8758385120d4e664dd81c5234243ac483539791364e5c30189b6a72f06144dc53958b1a26c44dc806922354e4e4dd864712aa19029c8c9bb013643f29c7c9bb01be037482b89ef0c8e16344d8538d87a627429c5c5950b1640329c4c77b1365459e8b389caa70f26dc2e88f6d0b9d46b641391aca70b272c8ae81852552226a9c1c9b7104e17f42e75381936e45744e588270b9d4dfe467922aa6fb226c4e5537b937619147a9863ea6f326ec82b84d7265a07129bbc9b70b1a4cfa9bac48b08fa27629b9d04f00d229142aa53678f664d9a9b8d12f201a16242e9536f9fd640329b6c23913a94dae7f58f79201941fe83f89bca6d305cc4dc536790a225a29b2cf7520194d8e4dd860909a6191a9b0c58d0b2226c44dc806902e14d7e89785d8a6bb22e431f535b8a4e46aa9acc9bb23e24cbc9abc6070c8d4d567ff900ca6a7181c320535191364d3e40f91f0a69b0f744df534b8eca45ea97bc9bb0c124bda9a4c42113aa4c9495553479ea646aa9a2cf551eb246aa9a1c9bd0c2e13bc3335341a3423abc87e533fa41226da99ec731139201ac99a533b8122401a99cc6050c8d4cde52389b2a45310844ea9229264a262299ac731248609cc4e453338a46149c80453318b26450a997c58f0b0e47c2994c19526514cb608a89b0a657180c2fe8268a653041c935532788c226c2992c23b0d7e26f2991c1fb040226ec45689d0a6431e9c4ca9278a63f0aa415789d6a63b03cc2b589b4a637191c4dd5319936200b44f28032a077120c24389b7021640ea862c9b30a42415c8a68a4523fd412e39889caa1674a944139167136e40ee0c28138a0a302dc8034fa7936214c479b900908c63e9c233503d831a065c4de88cf20a744bc3345041967a2d12826d04d20934124820904320b239fc809903f20a640f48078aa9154a41444db903b13620124551503ba082410c82c8e7f202640fc829903d201e2aa455289b3090e2a8a828d0412086416473f9013207e414c81e900f15522a94551848f136541068209047167a2d12820d041174243345cf905116e9403e807903b216229ac53490b314f6279c53e5041a082412c8618b4f169a43145b38a0916d149564dc8c4122ba310a98bd317137e49544e08cd70466335298bd31713aa335c35c8cd4a4ab335c92a8cd4a62f335c9298cd4a627365480f8d96a62b4c544e4931313a61e9c6df5313a62626d46de83251b7d4c5698989b51b7e0c8c6de53139b7e) (ReplayFast.packedGroup 6 0x401aa80c76b201153fe181878113a153f625289d8a67f26dc2c9933ea9f734e46a954f99a72353aa7bcd0f1a4142ee85d8d26a05b343c69353b5a76a40b29edd3db20594f9e63893e6a7cb31c49f251c5a38a315a92ad25518ad40fe8e28c5ca61f4c3c60154d597d2300a8e0cbe918114c5e5de8bcea61b4c345ea50cf977a2f529d8d3b1219d431e86390cea7af4f5c85dd0bb262e4ed69da9177a2ee46fc8e0520f911a483a8dfd1bf238b47148e4d1c9261f4eec9874fe39fc626d29ddd3bb261b4c349dcd3b127713e9e29b8fa6a76341049d8500fa01e53529f7d3ef207d43069f790c0a0874fbc8215309a7de4c22a7ad3ef29a94f5e9f793d6a1774fbc85d5317a7de4c5a9dad3ef276945de9f79176a3834fbc8e051bfa7de46fa8e2d3ef238947269f791c8a61f4fbc98753bba7de4eea986d3ef26194ee69f793b8a7634fbc9d8529fa7de4a7a820d3ef2081535e9f794d6a9e71f3437654f18f9a1432a77c8750dd553b643a85eaa9d721d425754e991d623a2a73c8eb0dd1539619880bea9c70dfc15c54e186fe0562a6fc37f00a153761bf8022a9b70e9401054d987de0fb2823c93111cd410e8219046a613410c98454d5a0862d5aa6bd04329ad430686094d4a53f4a7c5a9503fa07e2d4aa6bd29f16b1535681f8b58a08340fc82053b3a766393285ed0bd1c9940de70990369cff385473f50b79c2639fa9ded3bd1c1542fe85f8e0aa7874f0c85b5059a0b242daa69d3c31ba1534682c8dd0a0ab357c82a50d79abe435aa67cd5d21ad53366998d46a99734c46a354c99a663522815d02b1a354f2e8158d18a76f4edc68c53d1a7a24f2a9eed3d127b9471e8e393dca98f31a464054c598ce3202a61cc67190539de6098e76a983305473b5315982a4c529d6d3ad17f541368268bf8a19b4eb45fc5047a08e4332861d0c321994c268239308a97f430c984529fa53e2d0a81fd03f168552f67278e54a16b29ec85a50b194fa42d29d7ca7b275d404e53e93aea6234c4470453c5a78a404a85bd3c51ba542e69e28dcca6274c4c6e55013a626373a81fd03f1655410e81f9042a53f40fc94f53b39c7a4eca85ece3b27654b8671c92e0a06f387481b4e7f9c3640da81cce1920714ef66ef93bca17f37749de53c39b1a4f0a82ccd8b278541566b99054a1af35c482a50e59ade43929f6cd6d21c9438e6b590e2a7d735a487150e19ace43829eccd6521c14f5e9eb8d22a17742ec68853d7a1763432815ccf920554ede67b902aa06b33d481a53df99e640d2819ccf1206540be6779032a06333b48185317a62e40ba816cce9205d42ee85d902ca62f42ec67553cb998a4f2a9eeccc327954f3666093cca79332fc9e653cf997a4f3a9e3ccbb279d4f8665c93e0a7c732dc9f053b5a76a4f8a9edccb327c542ee85d93daa76b42ec65a53d1993a4f428e3cc9b27a14f4e64c93d2a39b325c9e953d5992a4f528e5cc9327a94f9e64893e6a7d3323c9f35177a2ee4fa29f2cc8b27d142ee85d93e4a2ef323485dd0bb18dd470663990bba17631528dfd0bb18b139de6168e76a62b30bc73b50df9856437a9e0cc2921bd437661390dca77f309486e50db9846436a86ccc2121b547168e290d8a4ab307486c50bba17649528e2cc1f217742ec60051c9980a42ee85d8be6a61f2fac85dd0bb17994eee5e890bba1762eea986d0bb177d43565ce90d4a1a32e6c86a50d39732434a9dcd3b921a1433e5ca90d0a17742ec86753b9a1762e5a866cb7721994c265ba90cca1972dcc86550c996e2432a9d8d3b12191431e5b690c8a17742ec86353b196de42ee85d8b50a08342ec5aa5043a0864102860d0c1208142ee5a090bb16514a7e85d8b2ca01f403c94f53efa7de4a7a873ce5921cd4b8e72d90e6a16b29a485a53af94d642d281bd037275d40e681c92e2a06f40dc9d85039a0724c229ded3bd27714c46988930ca77b4ef49dd5311a6224c3a9ded3bd23914c4698891c4a77b378c9de53119bc24c429e1d3c3277d4f169e293c0a6274c4c98a53c3a78646fa9e2d3c523814c4e9899176a7874f0c6d853c5a78a36ba989d3131b594f0e9e191caa78b4f148e65313a626471a9e1cd9327854f166c893c4a627363c989502d99ce40b29e5d3cb27694f369e693c6a79f4f3c9e453e1a7c24f729f1d3e3262d4f6e9ed8cb127bd4f9664493e49cef39dc9db50dfa1be4f5a86ed0dd27b1436e86d93eaa1b343649f65255a4aa306c86b50cf9726433a863cb6b218d40fe81f9058a17742ec85f503fa07e39fa85dd0bb217940fe81f9012a17742ec57190b9154e42da85ad0b5216229fa985d237261552ee3be89c6a97322bca5bd0eb13a543a672b90e91ca6394472790e71cb628ec72c520f9122483a7f1cfe313754e3e9c789b49f4f3cf47d35397a72e272a8d7d1af139545868b089caa31346244e851638b8e458aa06d40d13714eae9d589b6a6f313649bc5321a642274a8d6d1ad139552d624689b2a4d349a44dc523ba04a48ea905c10b2415499e8b39266a2b3407c8ac51f3a3e627028f5d1eb138145b6812916ca96715bc4e0517fa2fe26e28dac43d236952c682784a8a21f443c4db5149a2922742830d06113a5419e3999066a95f413c255507b887e41ea839c9a720e53c9679289b6a6074c0c4d851e1a3c22702a56d01b011952ae80c82d2a953)))) (q (q (ReplayFast.packedGroup 6 0x59c67f491fcacdf347c1478d1cacdb5904931942cacd744248bd9669a042498aa96c9bf0c1e54b2b33d5cd2861574e4e993f90456574c9395665ab9a50c4524964aac47588c4e956638e625002b30cd251a75597e3e7927cab470e2cad1565da75e114c85a565ba4c6594ab2cd1db1371595e4b887e2acab47fc50480e2aca73b744fc9426aca34aaca20564fac9659362c48593201a47c440a929cac9726dca1a9433103e44bab24d435149250c2a2ed26328b9591e8f8929cac8b01940588edcac871eb43d387ab249e2722b20c3150636401ab1fc91d12265772b1ec23113a9503ea0789b0ac775044a2255e9a7f208ecaf45639a8224dbab1bc851139558d62c78587201958ce4db9433270e163c90e5631936e2124426900d0b0e4ba2b17c6b12c5b233ca3b562b964a140c5935629a0d24212a9bc9bd137644c4ad89536ac4f06144dc562593a651bc52992a6ac47245cb10c69524e5587e62f8c78ac3b40c4689561b922e244c81e89beac3326e4034940cac2f41a4814923caa3b40b46a08d5b27da53dc69e8d572a3958568109008ac272044a4f56119022234c915560f8db24feab06cdc70f923722b05c81728fd582689d9154ac0f4c944ea55f38b6657cab02d3eb1b0d580e2d691f0abdb57b44e95601a2ce521aaffc9b7225e5742afecd4d0562352aafdc87b0fae4a12afcc9bf266657e48045403889e11242229403201957e630d94a0a44f489c9204f7b93aa46aca4c8f7b2a3d57beaf79008abef2f2c9698bc8abeb34ac69f8d5b27da3624a6990bf1bb242e46c393eb1aaa355c6a68d4b1a760ac469290071a3e0a5c68e51379f8644daaf9c5ad201957c675f8eb5048e426c8ce824aabdf44ec4669154abdb1a5c48b9272abbf577c4e955eb83260634a4d55e9832606348d555e7890211ec9fb55e59c1e4e9c70655e386de402aaf0c8271395577e9fc822b24e61a5c4df55dd93aa576e11889beabb31cc49c255d7845626faaeac52b0a4a4022ae9c695137d57464db9445147e50daae7c9bf032a052496f55cd9092213489755cb84ea4c9aae4d5812015571e9929448ab8b52047ac9476ab87512450f943cab8342dc85e55bfa4d6057496f55bdab2a42daaddcd0904ea342aadccbff02a22ff2adbc9cb0c021cdc9be55b584e601b4a0d55b3a72e50f2ad8c9bb0c0e161ca394f539ea656c295cc59f257156c67a692f4ab5f4fac6ec8d87217156b64e58fff0bc6527c39489d8ab5745744dc5245a10e49144df5151a2a213644da55a9937a4a3c804861728f1569e13891b0ab4b179c2ef900ca3b7476c08c89ba9fb73f6c91055a384de508a950d2a1138d55eea1993872af5568645987a31dc31b749fd5193a3263b848fa51d5a80e120c8ea559f89b2137c8a789b4ab3b2a8ca038aa4ab3731449758c52ab3335346a595970e0613ac27a9008ab2f35346a595830dfa2762acace0f23ba3832ac9cbcb02522f22ac8d483141e5212ac7c10b02220434a1584df13614b5e14392d6aae726e40a69572a2771efc89d558d8146027c803523da30248f2ac5c9c900da4812ac4c9d11162208c9105587936e274440b947f1fde5112ac2cb4f016a2d32ac1cd4d0e12352aac0cd1f05263472902d205139155fe4dd91bb142a5142abecf711ede51f2abdcfe123e155e67b88f6d28ed54fea9f929caaef3dcc89451379eaa44daa6cd4d9213d55d641291d0aae70194a4a557193624c9c520942eaadf233c97a556da25e50daab5d28f11aa4bd2ab4c9bb03e24962ab3d04f289555964e384850daa5052ab1c18f2125558682b80952565557e0c7926aa60f1384983555d8bfa26daaadc8b1104255663699454aaaf47c4a4f5555a74247c2951c8832545554e4db882b224555464ea884b109e40348f891411fca4a6aaa7c84b201947b670791ed1c195526827807100d255228f2d1e513615536085944aaa9748847f29164aa934acc36a89c8aa8f22c44dc89d5137e18a4085947d289e179c2ef951fa01a47c4a8f554593a21e149005543a0ae0254a15551f91964a6a8f2c48523c93bb677691a6a07f26dc2419382a37f042ca9954c786b60d5480554bf9c1e21ac70653b990224032807d3bb201e43248698bc12772433c5f691c121b252fc8688bc317ae2fcc82490cd17ba2fd4a608c0f2782531c8df8c0b277e3194630903f18fa31e463a93dd27a64f549f393b727924f1c9f194cb2a3d450e458881b2285547e9ef902f2062345c68a8d131a5a34a46928d431a7e34ec86b8d5b1aae547aaa0cf7908963df422393a127ee405aa9fca59228154f614091b0aa031ddca80553b8e5e2722a9cd1f124a146ce8d99008a9b353641245505938e1e14a82553791a64032a82c9c70daa20942429504aa6b09dc803553383e2073a740ce81001e275aa98c201030a09b2a97c9bf2a5b4404a3e552b89da4022a94c1b903624212a93cd4d0e06352aa90cd2f1a56533ca9055259022232c488552380d201c44e489b110964e2aa90cd431a7e35646aa951fa7da54769f58d891b0e534c85c8dd9217d546e7d09008aa1f543c4db55199396204494e8fe928fd545e8f889d4aa2b25e4a3f5513842e50b2a88d05725b5543e92f81f9290d54361ee947caa170f744ea91f12535542602389b0aa0f47c493e55058e5e5052a03c049280e26c2a81c08f012e) (q (ReplayFast.packedGroup 6 0x26cc7d393ff03fa15bca1e53ff93663e9c4e5970313a643d48db89d11fb64ffc0fd92a503de26dc9cd89bd232a5bd418f89c910965864806912f136216242419430a7ff26cc7d3856f28795c4629d949cae0743d49d19719137258648ed89b12e0627440fe943d2e2209b2b81c9b70906209c81f9431287a5734b89c1ef137943d687a885313a546de8db81fd287a09b4b8889d3070a4654a1c877f0f061dec18f9491271a271c4e4916706ae0d442109713109e275443e91f11372482c80e916b20155c469d1884d10925c644dc961923b626dc4d884830bfa5c44b2586912bad46de3bf89d0adfb4e8c90589b8ae0326f4b0394792902185446795dc9ebf0254035856723fd55064d8942f0ada5502a8fd51f13a93e9e4e58fa72e32274c21e89d113661dfc21c89d521ea07ec4dc971502162724a25884b14b2213c3f1856f0ac615b4a2496072e3640347af89bd2e02233c83680d50806459c413968d1f0f44e4a434f5fac0e27543df971913a643d4b0c89b10f764c1c4dc810b2896413cb8a89c9109e513c4e8877f03f608ac4df95a51ebe3e1cb7e9407207642cc8db92672442074c94b86352e053e1e4e8877f13a644644b6914928fe43ac8b39183290e03540e99532adfb212c427900d209e26c4b7e8f731ee244a4a4e86dd226e4b6a7afc9d50f7e26c43dd9307109e27443bf882709065c9ca3f896d2dfb26c44ea957125661b7489d96fd1eb611242228f5f11963e1ca4e4fa7936e272c4d98fa713a643d421c843d2c3227544e889b1104e1dfc2418fdb20de51fc9ff939b137a23340f79727207e50cca248895046a08ac3f1896d0f764c1cb03969cae4f59642c4939f201a212c4e4569d93aa5a743e187c7136e26c424189d321ea26e4a1894330c0217ec2b39725201a40a47fc884b139201c418f9369230650b477e909f1d0e0fc49cf8ead29c20552b92cf752e494c96b1494349f4f3e9c4e889cb087627540fe8853137221444e4807126d226cc4db93a3022a26c4241965910924c94b93966513794c96992856f28915c9eb93856f28915c9e4db9659137204544d884832e3e27544268849022e08ac9fc91fb137e494488087bf0f8e1eec3e193072e4e2924b3f94351ef23ddc2cd90751ed15c9e4db81151362120cb2c9431241642047f78601201a5c967bc8f770b3650bcb91d6e729395c865a7853516995c7e43e887728653da6a17949d0ada5b9a7d3c9cb10a626e442889c900e24da44d989b7274604544d88483022e5964424884d104e482c81f94310c0217ec43e95cd137a07bca248a1f2c0e08ac8fd93f913aa49444df88cb119a44048068f770b3652747d38f690f8627627aed4991eba51f2ae3c6c52b8d5c764e3872d2ac957164ea95c52c1145664d8930722b255c42279008ae37272c21e89d110224ffab8cc9b902164e8ab8bd5f328ed5c564dc810b273d5c4e88c9348ae2321249d196592c9650d4b87d70713795c360c9862921f95c2e1d381ad21095c2618f89c8ae0f581c4249638ac0f494cb034fdb9faa3f6ab82c61528ed5c0e4ea947f244225b4aa3541589125052b80c9d321ea27444ea88cf20da43bc43b90eb255a5bfe88c9182a0f71cccb7b907aadfb26c4425884f2ae2113c80656fb863e493ab7cc9cb14b254fcb7bc9770fc55bd64e888d328fd5bce7d791c2ad1f0d64b4756f193720dbc0a79368addf597480756ed926a5a7ab75c9b90292041ca2655d7abae26f2b74c58923e150364dc806d28195b9e79b89d8a74f4e9c88156e584fa47d2b71c5930dbe5152b70c6052261557e083955ea8170d441c99216abc726e41a883572bc6502aad7cd2f1a86435cb068dd52b5d5a96ae796a5222556be69596a91a7e35346a58d5b05664fb48058d892b0256bab6fc8f728ed5b6e41196daadbb44ec3f15639a7f208acb1c56a99baa5aa2b6dc8cf11522442889c9bf2d5a063488956d984ea5152b56c3732d595b5e4e589c12282458c99789d508765b34a1d91fd2bb55b5679c9464ada7347c5118d1cada334241418d0aad9f4f949ed56cd938210ecb65c23928755b26115943aad8f3144a098c52ad8b3e94993568793765a1c4db56c38b0e4b9aad7cd2529a634ec85f8d572b5d5b0689d927cac3b4f8cb0e56bfa24e5102b52c39d2d495af65a7852916995aee62d8c74ad732f2cb0b8bc8ad6f31440c98c52ad6b2ffc8808bfcad670e5480356b1a92a45fc0a4900aabe3080caf856af9b8e3724b53c32d064e401ab1cd639282247ecafacfef20195aaeb06968b1baa34bc6a190d72d5657d46a696a71a955ab61ab8389022e569ab55cdd52d165aa6b069520ad4f0acc80552d1a5a2272ab52c35128815a8ea6a929f218e4c5ab50cd4d144e352a998c81f26614b3e4e58fd310ae4b3c9a7569f93aa40348f888db25355a76928887b0fc55a6e9d7845121695a6642b92aaad2f342436d8d0aad2b272c80691f11026527ab49d4931442463282fc9d30d2a417ab48cd4d1a960ad415589d6ad1f0d4c805568d9376042c8dd552daa5a2752b45cd830e723602b44d2511fd245529afd35f136d5a1e97492e70c0e59fab42c7cf25095a0e1cf921aad031b8ca2a567f902a207c806567d979641a45e4567ba02a275ab3cc0b7285954b6b3a952d2cef44ec9285675937e217c8f895a50c1a51f2b39c2391379) (ReplayFast.packedGroup 6 0x4e1ca199107201a18bc8138fef1fd6558c80591fb22de50eab94c9b7104e1dfcb5193872bea2442aefc9d32bbe1a6ca1d4e799f4e26e40c289b713962744a5c88270efe4882753c385071649d44e986910d3621444df965b13914c968b38877255650faa30cb252b1a2c9aa6dc9d3223250e283ed12f22e9481690289c8ac53342413e8d0aad5744bcb5556a3936e5114a1b95d12cb25a8a9ced39d137d503e9fc89bcad4726c403594d6ad57585c84255fb9ef255c2902c06b240939ee8ff8e7b284d3fc64e9831f23293d7eb03906aa31f3d3c8c755ed9f4e57b40c289b8a3a732bc10e8caca0f70d6cad34e9da85e4acc7ab8fd59f4a44eab52d4d524a94e6682b84df273157b6af689b31f4e272c1298259136e3eb4b528fd5104e20544e8843d0876274c4dc89d510a221244e4900d265a3a74ae6964b22ea59642c389b12b9702548dd532d80e2120c99694d69d3b26f44db88151faa274c424900d203a26e442889c900e2209c4e8882b138e5ab444690f51d3a441cae590570136025404889b122ea16242ce8f79148e4c9c96d82750ace41ec73b942d245e474c77d958cab9740744e48071136e209c4e8882b138e5ab44e991bb22d2073c2c389bf032250d448b85df2c461a547bc863d2bd6595483d82732b953a764de901d139201c44db882713a220ac4e396ad2cb20454a1a89b10b3a3de452387e30f761efc2b39307264e09d474e809b012206ac73b90849d3b26f44e491ff2ca641ec0c88e9ca0f7272418d882713a2459cb208e77243e5102b52cfa7136e3eb4af689b3139643d412982592d4a10e421e89d513a21dfc7ed91d1244251fc4de894f224e5be483d96f71392271c8a0831f1ebe47dc8c189b109065744a1996590c7626e48dd807120ae026c921942525b609c477c958d2c2e474ab52cfa7136e3eb44d989cb13a6214442688491372272403896a513a2482ca6b9387286e40347f7877f28fd5a967d389cb136626dc7d689d3208610ecb5289d4a08726e442889c900e226dcae694372416535ab52cfa71396274c4dc8851139201c4424884d136e3eb4af689b321ea094c12c96a5208640348f8902722821ccc4e3920b1fe250dc7f7947f08765ab4b5889bf122e57ea821cfa71396274c4dc8851139201c44db8fad1366482c9c394d7891a3fc44e34e7793920e7c1ce90072c82402c156922ead4b26f44e589d3137221444e48071109221344db8fad0ef61dfc3c189c727e65a949058ff1270e50dc80691f11fde45043e992849fe3120c7f856a593a24c2c48b96a4abdb3e9caf6818513713a7674e91a6a09b41245ed8bf5181e4f046318c7d209a39dca6291cd27a24edca6b904321a22f0c5eb8bf118164efc62f8c7923964f349ef8d17299a43248698bc117a62fb460390d918b631d49f493cf205e3454b558d1320624f8c9f08cad27ca5614b519254a9af2cf4a6b56f790f65bdaaf6c9b31f4e385c4e5826119ca094c12c92e3136e3eb4af68fd510ee209c415888d1c1e274471b89c71a6e10f421d83a713a6391c4dc89d5297a21240c18189217a59fc85b940f012a06bc4d884830b1245d4b259628a81f40744dc89d310a22724038960d109237541da83a71b0626dc87a8a470fc61f242b38b6923fe3b74a0795cd22ea26c408a8273220e3da4a0d9489212241f4743964b2c823dcc7b78587212e424ca6d94dd041e055c0d3815521363c8c0ee949705325182a07c9b910a227240388d63109230641c4838b076a0e9c4db90f51c0a2e44a0791071ed23a1c99289b700e23da455289bd2d6e321c18a95bb2cfa4b046d48be318da424c8bc8191137e32b4b2096b52cde3a9c59291d328c241a473c828522ea50d44eb8f7301522cf48098b4f201d4c960d985872649503e4db970b022a41a4a0755ed936657b4b9489b8abdb10f44e8877f27355ca67d389b71f5a26cc4e589d3109a2124b9489c7091a50dc9c3900d1fd61ccc8a057299f4e272c4e98851139201c44db8fad13665ca44de95cd24165744a1b8ff1936202547b457299f4e272c4e98849109a26dc7d689b304a60964b948ff1012a06bc4d884832ba24e1cae69069201a42147f783a728fd3fc6b948dab2d6e3e9c4e589d310a22724add8071136e2134424967d1ac6306472381892582060c7d68be3136643d47028e1704c23394129825917224b8c9058f69154a4e1ca1b9595201a573483490271fde3fc47f58c8728fe347c8a0843b071a0edc1d3838b07120b646ea89d5297a38dc8e990852d623604b0690bd036606444df8cad216e31b4af696b516d247fc76e83152c823a9e8248bdb17ea303c9e08c6318fa47349e493df1a2e4334a6094c5238e4edc98490d117862f5c5f88c0b277e317c63c91cb278e40bc68a8d2f299234a46a290d71d4e56340508b3d2d222c9c6ac90c127da43246c490d329a62f0485f8bd31bb22fb485c8c071b0e43649f58c5b1aaa31d46a093e92c3a3492b94cfa71396274c424884d136e3eb412982592e5202540d789b12ba257348349085074e48c4a5c89d0ae533e9c4e589d310a227240388849109a26dc7d689b321ea1dfc4e8843b071227549058f69270e50dc8f8900d2282409c7f787d3250a5ac448b89be9ed3123c2419665936209cca0d5563820e558ab4ed069288941ee21c907b13a94ffe18e90069f4f))) (q (ReplayFast.packedGroup 6 0x3d7605b8535200e40848bd56fda70e50dcafa922aa07f26cc4dc89cb10a22724038905d136e4cb4aef893b12ae1eb442690f52c324e8c4d891db022e40fc4e8843b0f561e94b7e88771eba15bca244f5d93aa4da44dc9607240e49444df913b22023d72b7ed5df0f4a1eac4dc89cb2746045c8ed89b310a22724038905d136e4cb449d89570f5a5bf4a2494292cce26f2b7ec5fd2df950a64ea90f526d221344dc9607240e5c1c4df9429220221f47ae9676a07f26dc4268827207e50c4a2495cd2e1d57b6466947ea753233c9d455dfabbe26f44e590f52bda3e9c4dc818522ba26dc7af8ff51cf2536c42895cd139249d48b38827254a59fca1f9127136615bc996906b286a581cabc4e799ebe3fd47d389b9030a26dc8ae95df137a272c87a95ed1cf2272403896f92b9a49d441392a5105659fc4e889c7203a0e244d9932d22ea50d44d896590b0e3dcc04a8273220e424c84894891d063a8c84b94dd034e426c10796b101c6590490f839b243149d67d389b9030a577c4de89cb2bda43d47af96f922ba410c4d94f5f9f4e26e40c289b72bbe26f44e590f52bda3d7c93a916710ee209c952943f13a2449c4d9856f20d6581c9a4932523ce08c442495cd137e5c14b3f52759ebe3e9c4dc8185136e4574aef89bd139643d4af6927503fa26cc82189d31fe2482c4e4884b14b2213c89795d1288a50dc4d88095234215bcb6b52759f4e26e40c289b722ba060caef89bd139643d4af689d11366410c90589d328723fc44e4877f10962964427947f20da57fc897916113aa26c4a229437203a161c7b783d907ba02540349451211e52547418ea302aa426c8ce81569ebf26e47af89d3070a26cc7d3956313953d7e4dc8e79139201c47d38185136e4574aef89bd139657b442495cd1ebe209c952882b2cfe27444e3901d24ea26cc9969175286a26c4b2c862f1ee60254139910721264244a448e831d46425ca6e81a72136080c107943b0d36594a7afcfa7030a577c4de89cb22ba410c4d94e79a422274c1c28e791365577eaef8ff503de272c87a95ed1f4e26e40c289b71ebe536c428930b27f224d44e4943b2d165ca48b38877104e20acb3f943f138e4074893839d072e47e48895729abda272c0f795df1fea26e47d3818522ba43d47af94db109a24d442889c927f250ecb458071136e26cc99696a324164e1c80690271fde3fac8a097290e66271cb5696b1137e47e41cb93f32cf32894a1f568b936e274441392210efe26ca7afcfa7137206144db95df03de272caf68f5f104e27441c289d327f250ec2b789b29ebf3e9c4dc8185136e4574aef8ff503de272c87a95ed1ebe0e141c489d310a2213498593f9139250ec03889b3265a5a8c9059387220e40348138fef1fd65ac44df891723f20e5c88196ab1e3a063c8054f5f9cf226cab7cc9d322320c7c92e55dfabbe26cc0f789cb2bda3e9c4dc8185136e5be47af89b913665a2c04a89b11f4e06144db848322ba577c0f789cb21ea57b4ae8938728663f74b2a89c91fe221248068fef1fd647ec2b7943aacab212c9b7953eadf326ccb45809513623e9c0c289b709064574aef89cb21ea57b44e88827270257449c38fdd2df227247f88849201a3fbc3bf947eadf33e9c0c289b713962744413915d2df1577eb4581bd035e02544d880910136415c4d981ef139643d4af68fa7137206148ae89b70906558c1c2838d071249d44e995df10a2213442491071392057cb2a882b2cfe271c80e858922ea592c2ce8f751ef23ddc99382751cee4864b55907f243e581c80396412cf25272b2ac9b92ba24e1c80690271fde3facb5891fb137e1a44a1d5563830a26dc4e894b9104e1dfc910568b936607bc4e595ed1f4e26e40c289b72d16558cb2a8f5fa2ce21dc413943f224e0e5c94d856f1ebd5956b2a95632d163e9c4dc8185136e45744d981ef139643d4af6920b22d246ec0e789bf032257ac4e98ff1062e0c744e490072a7e0e7caa8938d05fe271c2b795532d9a4cbc4ea5551939654fc52c89b7136607bcaf6877f0ade41acb66960713aa5544b7b932f1222511431a9410abd726dc428869513920c7c99692730c7650cab2ad68b1f4e26e40c289b7136607bc4e590f52bda4654b2a916710ee209ca1f912723f615bca1d56559372272cb4590f52bda465442889c900e259547d38185136e26cc9968849109a45740f7920b2d464e1ca1991692376073c883900d0c5e16344df95eb2bd23fac4d89101287645048d79226aac75a2c7d389b9030a26dc8ae89b303de272c87a95ed13a2209c9059169237626fcab196f913923fc418f88ad2c415be64d981ef2bda291c2b7947f2df24db4835556393a243d48ca877f20e15a2e7d389b91c2e06145f189b7031245749608183183226cc0f789cb21ea3814af68b9125c639e41c2838d07160e2493a89d31c8e214442688491392358cb5c8071265a2a94aef8b6923fe3b7418a8dd528c25a2cb948e372ac621dc415967f1c1e271c69b95bb22de486490f8783167a3a9c80392631b56339483596cd032202bc05280ab137e32b4ae989d5297a2d3c94996b518da424cb0690bd022a42dcb7789b0a2df0e144e981ef139657b4893839f23f63a9ca1d55639f4e26e40c289b71366272c73c838513a621444e4932d1092213493a838922ba07bcaf6920b2d46) (q (ReplayFast.packedGroup 6 0x2f22ba8c9d5122e5822ba7d13b13a9566e6288c532b3618444df574da63a2e42ba5c60d28e55d264de947914a251d295ec0bd257a427ab44d68926aa4942ba3c9b3148a4b6aba2c37523295d0e00b89b0ae83376473f8dd726215cfea18865125cd5cf648a89d4ae77167c2d19257225d59a6b349008ae731e7c37f9468ae6f26f43029478ae6b48f45e4540fac0e5ccc3ce917b251e503c8ab5733a4f251bcb1f88b92e515cc62b389b2ae5f454c4df572da5de50ec7d68a1328655cae96d862725e954ee1ba953b139548c639989caa5db13c4976554980d226c42c69548ac3b26fc302910aa9a73cdca3456ef89f626f2753d4b9070a51bab2cd0572cb218e48dd52ed89fe4bb4ac6516f93a220c43c29220a6db1ccc4e556218e72272a913c39713a94b361b692cca98301b44d850d58cbe51fa78eceb11e39482690489b6a01f272439792b528023f143689008ab3b105c4e951cf93a60f641b691ceab5f245c8aa5113a89a444ca2555b3ab662702b8fc9bb022a572ab7ed6fd2e3e56baa8ed71f2dfa5472b54d6fd2e3e5aa2a90d71f2dfa5482b4bd6972dfa5674b8f900ea78b5bf49e253d7ad2e56749eb5177ad2e56748bb51c9ab3a5a5c8e453bbad2e56749dd5309a6124352866d0cd29814c568669314a7df56749f750c1ab3a430294fd59d253d4106ace9040a61b567498650cfad2e433a9d8d59d2761434698490d0a9eb5674a7a5059adfa416285dd6972b3a42ea9e1d6fd27854ef6b8f93bca62f5a5c98b50bfae3e42fa988d71f26215346b7e94d0a1735bf485c5313adfa4c4a987d59d2d2e4c3a9dad59d2d2e4ed28e2d59d2d2e47128d7d69717815546b4b8bc2a09341245ee55eba0922f6a8b4c6950d3226fc9f9d13f2875572eae589baa2273c6c75a900aa3f3012ca195729ac0e44bcb1c89bcad1706144db56d79eaa3ef480451a1a51e4bd2b82d0f5289552e6a5c838d13a14d2689383af28fd41fe897906920fd49d62b389b29cf343ac49c9119230d3d7e21c929b23e2272a7d3c59d026a5742b87c9bd119e43e2a0ac9c70daa5052b3bc4d928e1599e4dc806d20b541364e8876b11aa43bab5bd60704724fe48ab899313a9558eab189d2a9b3536412354298e62272ab42c06b063e47fa81fc9d3115a588a82ed2812ac31c0437c89d8a25b2754467948e9e3b3c7489653838ace26caabbc9bf29322934a4d512983f626ec4d986050d261364a384e77a51e402446a91c2a73309f436b89c6ae0f35343838d4aa5e352248488e8313ad3dae7d88f6b20121ee44ec51b7820a043c8054ecb8da24feaa7cd70329f139ce7398ecb13ad430e4909278a08b07bc92c53ada0ae18f4b465413832e504c4df50cda09243345f28be3275a2f245088bcaa61356749848b6916ce411486157039ac25a846b156fd9b525bf44e394ff1b555bf66d4877d1b555c7e4e58e0721ea3812824d0492d2f2edcb2c8bb8ab3b26cc5528aa32b3a123c4db53ad97b64eb2861d4f5218556eeadd9697138d4b06aef89cb21ea26cc960971f03fa4a94b7e9703236e274c910832525e15c7e96089cb21ea26e4aef971f030a26dcb83882713a24e644e589b92e3e0614b83915d258226ccaef89b7109259fc80e882713a220ac4e3885113925ab499680710f5a43d43d591092c864a1c82b809b012226c48ba85892b9a3de44de932704ea48bc73b8efb2432487c8035707ae3e4b044e590f52bbe5bf4b83939993a60c94ab1c38523295c1eb8f89b9030a457496089b31396577c428884d12ae410c4e489bd2d465c1c2b7943aadfb26e40c2915d258226cc4e590f52bbe5bf44e983252ac64652b7ec9b710a22134424894d13924cb4b7e571fa58226cc2b7943ca58326cc4e590f513724b040fd81fd254a07bc12c89b713a226f4b0c89b109063f6c4e9877f23693f6e4db93a32b9a476ca1852c19366272c87a89b92bbe4b044ac8325087210f44ea89d10efe3f6c0c2810b2e2a5864a2589c91362413c388884b109e54143d1879b2e3e5c9c9cc9167102240ec80691292aee46ec9c190eb137a233c8775577a0ae55dcab05383a126074c2b79448a253413c8a8952325654e664dc81850216513c758961913625c544e4843d13a25414a25904f0efe10e44ea939b2e364e64a3f9183201a23348b59009298e113c81d9128ae4f521c4fa9078ae3f272c4dc8fdb030a4b04b8a89c9109e577c38890f50216512c8279619136226cc21e89d10efe0c94413971f2e364e64b9392b29fb74b044d9843d13a21dfc21c89d52bbe0c944e589b9136e209c7ed971b24424e0c8ae971f2af61f748a0571fa65a120c4e489b10f524a1a9c1c9cb21ea577c4ac832513661dfc4db88272736460c88c96191362120cb9393832e3e5124b0387d124a14b064d98e17139643d470289b925823064aef8b9125c6274c7238851109a21243d68957129a27246b1807120ba26dc5f1932d2cfa2a9481f915d04c23394b428877104e20acb3f8e0f13a238dc4e38d37203a10ecadd96ad0f56590c4ea94bd16d24a1c82b809b012242f44d88b3d216e59742c496b52852592ca1a89bd190e3ddcb5b904d0c9231b2a14cdab0f0636a2b5ad5b92d6a26fab42c9b9207e45744d989cb10a22724038905d136e4cb4aef893b129a212442696fd087627549c39437201a47c47f796852281) (ReplayFast.packedGroup 6 0x3d7ca9990792e4e521cb1d89c722ce51f48d5936d09224c14ad28f41258a5c54a0b93f71e562722a99d4b90c6a18a431d88b1116622b44e997db2f9a5f4c4db81fb1f5a50f4a24863d2c0e580c4d989b9045626fc2b38a471ebe26d42b685630872275421e89cb03a654cc93a89b12e2a2724398955511e64df4a4f8f8310ce47c44b593a128fa55c42ee847927ed55564d889b313aa51fc8b3903b25b655c47ab913b291e21a44339554ac7710e44ea843d2e4e521c4e3916726da51fc4b593049ebf042c4dc56038872275421e89b703f626f4ab788cf28ee26e4085960322ce521c4d997812be64a3c4928f5eac07272c83687790fc2271ca4f96032e4d54564ea93f713b21f0ca475275812a49d44da4fadafb626dc0c289b89f4f47f4a1d57dbafa652e4bed89bd03de3e9c7d695150efe26ca7d6c8ad13a65f347d396cb087a23dca1d943d2c0e3eb44e5937d13721f5c91c94db22a93e9e41389caaa2b22b44e997cd2fa65f6c4de81ef2a2a5b2c4ea8fa728fd5b2e21c96ca9f4f233446597db137a5f4c45689d32f9a22cc458863d0c7618a431a89cb1f4e08e411589bf2c7650444dc8f61293e1cc43ee87d7139249441ba9119124e24a48c2900d063e26d48d495f9209e56949b44f61919a22244bb896b0fc651f48d596750a823d047b096d7136a4b144d895e725b550464e588ad13a622c431d8635258e26e48f8896b24725044aa39444ac77272c7d68253258e26e48f8896b2eee58ea7d3c9cb224e26f40f797cd28923eb4963937d23e21cc44e48fa70ace26ca7d3c9b5063e5e5c94491ff13623e9ca945515ac0e50eca2484391f5a272c4ea92c7104e5452bedd7d3115a274c458863b0c5218d4bed96072f9a272c41395e12fae50ec97781fd03f626cc8ae89b8afaf10e421e906d13a957863bf89b2afb722b44e994b91366291c2b389b52fb627244e58827236a49247f857db9366291cbe988ad13a65f3431e863b0c525f6caf081ef03f607f44d98a4713961cc495297d726f95786a1e95e123695f6e4dc97d9a8524e12bebd50d0a2a5f1aa86d2db0b7651e28aec9b722ba4e049c2824d13964b1c28f888128fe41bca2292e9224e196c4ea93650b323feca86921cafab3da44e357d38ade26cabe8c82526f95f3ea9d937c9cff5f2caef50f5a1ea272ab92cf6d2e49483e87a920eab5b3fe4ad65733ae66274abb5ce992ed54c469888e7ea09341245fb5551a0922fd2af5d5eb17e94c269849550a1a34344aa857cda29a26cabe5c7ad064a274a8a6c571229a2702992c88b264959564279654acdb59b44da5639ac0e58e2b58d6b113715936b2689caa6a34d444e557b1af62272a798c43d1e615c2e50c970a9ebb02bc7ae56f790f25bda951c8ff25455466a8c89d0af6b5ed44dd575faebe26c28efd1df13815e1ebc389d0aeb30804bac570da9725c32b42d685136959deb3b89baaabf557c4dd55a38602568ab17d62f13794ca699489baaf93120c4d9540ba8162742ad0c76f2b4154964cc9524a2af581c8ab573992365ce2b93d727136d411682289baaca7594c4da5591ab2226daab3d1db2acd54fea9f89caa28716548a1565dacba26c2be3d47f0cbe50c2aecd7b7242257644e557c5937e270411897bf02ba4bbabe1d2eb25bd5f0641388cf12214d465329350af7f26fc11883dd25bd5ef63289649ac9226dabddd41914ca4df2bdcd3f725a147864e091f3287647848ae96070456275487c97b0af6f26a44e557b58d264ce2bd9c8272221405e2fd9016aa9f213caa757b18e624d3c427884b23e259fca9f57af90a251ba798c9d30876272c4ea89a310a2417a795cf2b1e6255c2bcdcd3b1a7a5e6c69b57ad93a238d44568e4921795b86b7089bcaf5722b48b8938c9d0b3a144eb515f8f7a457a97fd6d125fe2722784d2031e12512abd4c567136959ae3d5966b136945c6a5c9170af4f4c4c6ed57a5a24e516abd1d127261625bcbd0c9d524a643ea9d4d3a913a15e7e628941318a5596eb2d89b4a28b5dec8a29478af3b44847dd946eaf3734d4b6994f6af3326f49479474ab9f573c805579780e226e2bcacd872ea94d1e04a9092ac5b58b44de4f4f9e9e4d1abc9c0af20a15e46b4b90b6af1f4394baa8d872f1b4fac87197031aa15e2e9479478af13143c28a942eaf0f23343b59164af0b4a3ca40556faade26f2bc1c9bf122e51f2876c9b1138e43b4a498275090e4aca944d28913695e067e98fcd137a233caf9926ea75b52e49d6577f97da2fbc5f19593262d5df67f08f6d20195deea3b8fb528f15de64e987ab24f1547e4ea89992a3d3dee7bd899913a95dde0fd9775830a50f2789cf151e26440abb9c77f13655dc64da91ff1dba0c74931576f927a536abb6d4911dc650fabb5c9b101563a7c05289d700864232bb4c56f136545ce8b988ad287d4f0ea678d5927da36246aa93eb1b0e4f0c6a893d91b0a4f149de8dd51bb15d9eac6921aa3332d3c5a696bd233226fabb2d0392ec7375cbb0d3111c21587e4d890b10032404a8d7d01913b1434e86991aead8f4f249e68caf23965b1cb0f57559b124f0c85c9754ae5f5cbc4de575f8086003ca45575d8c1a4c6abadc7630ede4022bacc9d103ea26f49d489b2a147271c4e48275214556eea039482ada35b44add89b0aeaf024c80357559bb242faba9cbcb2be6))))) (q (q (q (ReplayFast.packedGroup 6 0x5ccca185425a4ea27244da95ab284a01c44dc5425936e512c08589b8aa9b56ac2fe89b9136e01c4aa6555d83fa07fcaae89c0a81f52e431a863b0c7a5f6c4e89275295a489c4e988b9117618a4a07942503fa47844e054259392274491394251dca275421d89c10ade26ca772c9b5229a5e5c8ff97cb13a6272c4d192792ca6417c95889bf2cb602d481090091366244c4e589a3229a15bc77289bd251e518caa397489dcb27044df930b031a4fe40e792df289205744dc554793963de48f8900d1fce4a72a12c9c9136a5e5c4e589d1244e274c0d881bf012a26cc4d894252f96032c2b789a3148e270493c843b2616275482f92b12426094c9fc89bd251e4b6ca6b91a0a84b26d404a89b1136606c44e497971396274491389d3229a50b42b789c1087627544d1856d148e158c95894252042551c80483ad05fe3b944e39553247e12148f8885710d2500c8629789251e13b44de91ef27ee04a4b6a542593a6272c4d1914d139226d4bcb942d1366026c04881bf2cb6401c4df80b71df6245c82f949b284a48bc3ee8a2124f6271c8f8926d2aa5551e4e8843b13aa274c4e589a3256226cc52381bf03625e5c81095472012466c862928f09e226f41cf921b04a6512a8cdc095136226cc0df89d1090e535c24289b7138e0d74a20919b224e0e7c89c52b193a61e7448a9278aa8f40844d98563148e15b44e989cb134602544d8979713a2551ca20839f1dd226f495886bb2bce524c93d91f12812219c9fb93a10f3a45ec947853328c5524e4d88a570e72490c39589c7292643b413a89d9090e3cd499355e793a6272c4d1937d2bce4a72aa3c9d31396268c8b392b726fa579e4b987dd24f1503ebed89d1295a489c4e989b5229a251c96089c10ade26ca913c43d138215bc4d951e18ade26ca7b0c9b5015e02dcb2090071db247faa56d4ad1ec227048a697db13a207f4a1e95ab1396478493a89c90c76489cb1d89b8a68b272c18f873313a6268c9be5227a86626cc4db89b5265a26e28d4c9a32e6547867eb9167295a26d493a89c9229a5f6c4e894b923c226dc524882b102a271cb1b89c103fa50fca48976d20d60c04a7f9797224e26ccbed89d103fa55544db94ad136a49d44e4914d0c7a18ec31486352972596c4df91a91fe222ec4d19227258251f44dc95a5265a5254a1a92db037e4d14b7d940ea35326e487a89bf224e26dc1ba89d3265a50d44d192272e6646ac7ae9108ac6f15bc4d951e1a3c23d862b789b2acb726d4948964106360244b2d51e1ac7626e2a56c567136555568a686c71e57581ca1d535b937e24849ad5227923a245c9139130a4eb26e493a89b11e561e9ca5c86350c5218ecbed88bb117255548a689d1295a2704bab963b03fa4844ad589b72876272cb038731134656cc9689167287e26cc8938483286a5ca4b9993652c7e4784a3e54ad8ade26ca93acf2b297218d431497db117655548a689d124ea52b44de81f3137204540e78f6113a25b34b1b943b13aa272c0eb89950e6250fc8b395b2a95b18d431494b92fb63cac45d88b9137249d4aaa914d13a20454a5681f3039e0764a1d856f136552b693a9555229a2744a568f61138258ec0fe9211136e50ec4e596070e62268c9be93f522ce271ca1f94912eda26cc89383010ace4bd4a3b9131136a13bc947940f2c7e01a481194109ec315bc4d954ada29a2744ad597570ade26cababc9c103fa50f2992c39513a954ce9859212a27327544de92f522724a3c8f89132a34326dc2428487138e3cc61ae9482aaab2744aaa87a7229a270421e81fd1e6210ecb1b89cb137e27549908731134624544d98a470fc650244b6897524f656aca24822b234226f2aaac56f13653caebed89d113a63cac21e89c10ade26ca795d7db0c7a18ec314863529723caca6d9439232a26cc77989d12aaa274c8a6856f138250f4a1d95ab2c0e54cc992975713714c968a6856f287a56ac4e89325287e459c5129123138d4c964db8567136a0c742b789c1229a50ecb038ef3224e3b8c2109007012250440669325090614544d892f503c6075ca568025039d4c964ea89b7138250ecb03943d2b5650cca1a89b9209601a44e59571264a3de49a75757936e45344e89491271a459c89389cb241657e4241851513624bd40eb839f039e0274bab55f9936e50ccbe6d5ab0bfa50f28a6d14d13653caebed863d0c7652e44dc8f2b2f9a274cafc89d12aaa3d848f9816b1366159c4da91ff063a0c5c8d455f98ade26ca8d4c9cb06da0dc44e891f32b5605ac0b481cf136626dc4e885672aa63b744e38ea1200e5db48b383512866402c75c908e9ec3274c4e58731136e43d44e8955524ea26c47b0809b012226cc2b7848323e650ecab896492b563de4a19934f22ce2754a1f976d0842401c18b91869ec326d42b389b2a8233b744da9771200e02bc8d5555583fa27042b789b29e5726e4b1d856f136554ce4dc95332c772704be69776aa6715bc4d957dbafb627042b789b29ebf234c898560393aa26f4ab788cf226e4552b16c12b024e58b2bedd7db1352272a7d6d60725dd5f4e4e49257110a216493b84a313b15f6ebed97cd2fa64b044da57d38ace26cabedc8ad13a65f6c4db81fb2f9a5f4c7d694490c6a18a431d863d116222cca1e96072c0608ac4df843913aa272c4d98a470ac6159c2b6971b136a) (q (ReplayFast.packedGroup 6 0x5cc44da9231137626e49ad917103ee26f450e946d13a65ffcaeec3751fe15ffe4db85990b4a26cc4e4954f2ffe2404aee858f2ffa1804aa955dd936e16942cc89c92a9e20ac89795dd0c0250647fe8f45256957764db912f2ffe16942cc89c92a9e274c4d986590ca2167c27b84f309de45c4415973b2502515c95a86d1251e429c46394eb295e3cdc79c95dd3002221c8ee91f11ff6448c4ea94690c5a5f5c8af945eb00320aca0c95ab0bfa5fd2aeed7f928ce249449695dcafff26dc2d285991392553c4d986590ca213dc279882b2fee554cad585fd0c025fd4bfd97fd939213cc7ef88bf28ae4a3c38086f925715fee2d285991392553c2cf882b225e5ceca4f92b52ff34d948f888591ff627544ec82311e6e5272bfbc5b526f951b610089b703fa48c49ad81f7137a26cc4dd882b091a293cae6850f2e7e16d44d1937ca6b726cc10089b71056123450e94372b5617f49ad96072fe94d6e10089b71366123441594370bfa56ac50e935b28d95fd68a692ee9fdb2164a33546da29a4bba9adc1f703fa26ec10089b71366123441594310c4a51dca1b86010bf656ac4de8a1d049e4d6ca368fecafe73fec806546d8ace26ca9c7d25724ed3fb64e989bb0b1a26c431686250b1e161c8ed89b9105626cc24689b524624e54034939f21ea0dc4a268fed04624e3ca9d89d49fdb27244e984f709e613bc27d89bf2a5e440473c94a1234a1dec7e3900f251e3cdc36889d928ae3e2c37b538f846226744ea535b937626dc4d9848d105650c42c689b10c5a18942c7858723b650dc30085fb2b5613dc27984fb137222ec947935b136a48c49ca80691fb651349b9938f1326221c4ea823123b226fca3e91370a6e3f14ad289d91fda51b29b9c921122a57729c7d44d13724e3c8d5952f2dae0dc493c538fa89a08c410489d5271e54ec8d29278a6b722ec94789b926b61e8411889d511b647c44c98915201a4944424913724f24dcca9d57f1a8621894a3c57ef840226dc41581f7137a26cc24694372b9a4fd2bf6c37322294cee04d933aafd721449be53a7a74e2752bcacd551aa243948719794afd357044e557e79b0658846c057e580e226e2b1ed63d25dd5f8eb0393f922a95f86a228f7725cd499e1ae9266aa831944a3d5019a2e20e14b12554da1ea24fca6d5267a4ce272aad7c9d50d6256ba927d24f13693a5e4e8882720d957fe440885711120614aff578593421f8a7c8c9bd11aa3e5c7c89784a4cf1ccc4e35111a24e459c47d943eafbf26d407780a72859476e8ed89b8a84f51bc7fa92729cf7274c9398a5b22393c16787944b1e0a480a875c1f5040241bc4de54039a6a5d54b698d871d0b34949f58d411aa94d6e45d935b251d5a76b4e89b6a96f0f74a1c56c9ad9227028b8d171296d49064e49241245e0b54742553b9372512c4e590f52a76555a8aed14d22b939de11c8e7713793d7e4de8fcf1ebd45768ae9403070a070c87589b5138227444dc96fb139627244d492c12fb143ae8ae89b5280627041c289d1037607040e1838f21d650f4a2489cb080610e4b038e7b284e47fc4ea8ea9209e26a4bef90ef2a4a44449339201119a233c41394872906271c4de89b724be048c0928e97008e26cc115902913ae26c42b1954d137e462480c84df27164b6caa0942f2566220c7ab939f13921b74804913b12524942befc9d10efe26cabeed1f125a145762b389b2afaf44641ee91aaaa135424b32523fa47e271aaf0c999104e54faa94c77f136543b64df97bf07ba058492e537f93324dfaa04d60728f1524e4e897b72bcf1dfc91051398b0e163caa7900d2832486e7ff8ffb28f9466e0a5900aa4db400ca5056d593623adcbc4d08d13d65222a01c56f136548ae413922aa81b50344e4523f936e497cb9355478486494c4de86bf13a9478624189b10096506c7b4827d13921e8c9fd57c9936e011c798540fa81e4b4aa6bc56f1365553624384911362011c4e34ee593a20d7490b555d904a5f3aae0c9d5297a52fcae05391a7224ceabe5c3c3077a4652a7ec4a329f95f3e87a97ceaeef5ddc4e0548d93aa4554532948ca34b4694be589b4a81f40a4af9522780da2722b8bd717137952b688a944ca4eb5bac80557db9a6e5b4c69a54b9a972159c4d954b9a97227042b789b2a97352e431a863b0c7a5f6c4e89275295a489c4e989cb1346503c87a88b9117626d44e4914d0c5207f421d89d525625574bcb8ee5036206fc04d89b30ade291caa6944929ae26e2a12c39f05fe5102a6bc9b3030a0dcc1b789b729ae4b6cb24928f137a4bb491e91a6aa9b26d4a5c86350c5218f4bed927513922744a56922713a622ec45c843b13aa503c87a81fd2aba3b940df97971396268c958914d04a6581c4dc944d06e60dbcaa6893722120824a96555dafb62744a569227281e272c4da95ab229a5f6c4e881fd0d9a5124b03863521ea274c4d194ad0876275495888b9117649d44e48629137201c41b9836f2a9a24dc88496430fa206fc928910d2cea5132aa6c9b903fa274c93c905f27f258fc4df89b3137a5bac947900b2e9244bc4db810b221d503e4e597db13a249d4a56922713a626d44e4914d281e55344e089a3258218d431d97db13a249d4a56922713a627244da954d1382268cad5914d2aba5124a128a491372586403889b1289606fc08596432f92) (ReplayFast.packedGroup 6 0x19444d981fd2e563b2c287947a9d975f9cbf781fd137608044d989b91d9601c4635959b18322f8c4db81f7137a4aecaf58b3d25864304b988b6921924c245eb8bf118224f046318c7d219a531464291cd27a24bfc8d486cb19ca4edcbfa86590ca216642cf84f3143a163caca912f1c2e4d1487a8a6310963fe47fb8ff51fe24e549b089d31c92358c5ff8d4d077e0e0c12b831f181638dc5c891ff285a49749df90d31d32474c10b8c5f17a64f244df949d18f22fb49ef85392396301c68b92fd278e4364696902f18b6532468a8c75299e34a49f48d4527c6356481893ed1a2634946a08d5527d6361c4ce97e721ce275497296af217a42dc6ea9754a68b07dc4de97f5040226dc0fe89bb0b1e44bcbf789b313723b2c03891db0b6a1964328859f09ee13ccb989231105628749a2941914ca4d9442c8ffb13aa27644d189d3273e0dd412b925d285a0f748764ecb83ee26f4bfa89b303fa5cac76586510a1e51ea765c201136e07dc4de97f50b3216944e4954f0b3e26cc27984f703fa26ec8d492312e5620ac2c7862b0b6a44bcb9d941910b23fec4ec89c913661dec3ef87d91d964ad4a69928ea1db26fcaa4c53929395fd60fb89bd136613dc27984ef09f607f463589bb2b36080460c8be3136e4aecaf58b3d25864304b988b6921924c245eb8bf118224f046318c7d219a531464291cd27a25fbc91891a92e5626e4415848d143a439c97f9437286256ac2fe85fb0c02476c2c3858f0c561874bfa939519ca5524127960721ea4edca268b9124de434c5e98bed181a4efc62f8c7923964f349ef8d1721da26fc6568695278e274c724902f273e0dc468a89c91ac25ad48808d2f2b2e301ca6490d918b631d49f493e32062344c80792d11c2e161c2c795952a764b946ea9402a01f27244df8fe9201a216492b8ffb13b2527429b8f372012403c7cf9458a8075f9c6978d2b1a8a35649f694cf11f21f6471b8dc9217a42dca019520aa77161c4ce953aa1db163c2c3823104122754a1688db234a40344ce953b254e244c4e957efae6226d2b50d7551b0e4fac8718d632d423542a04d437286256ac30e940925dd5fc64db848d2aa65924926c5b52a815d8e85c93131bb25d8a8d4d1a92e6226d28d4d1a90a9a46a48d281fd137608044dc8a1d03ee26f4b95924d13a64534bf88fe30c0a182c4df97ef046243b44d797f4afe345340fe972b040226dc4d990f1136226ec4dc8069246228740fb89bd235249344e991a52b624544a15953b2fe22752926d1a5136e26cc87889b125ee26ec4dc848d249a26d4034914d23fe3f8c04b86052cd626fa926c9b30f421ec4926928f2e8d46a60fe972b040207dc4de8a1d2e6246a4b1989a3136e26cc246882b137226d4a36914d2fe251ba7e3c39521f551b6a3689b6afe326cc3bd89b7091a48c4bb489b910565fc47e35633a29a58cc4e9820103fa28740fb89bd2e565cc48d489b7246226cc4dc882b091a3f1cbb4877b2fe13f1e4db89b321e226c44dd89b9136a01a491895b125ee20ac24689bf0c0a51c4a398fe320ae139418f831d062e3b744e497691f8e56aca1b965526f958ce4e981fd2e5608044db89b321e226c44dd89b92e6226d4034923103ee26f4ad892f71056123450e9633137e1814a38947320ae13942c7914d1fc65bec76e831d062e27244d78fc72b5650dc2cf85a50b4644bcaa7913928321abc7fd936510b2526c2b6853913b13f1e2c791db137e26e49779395289a581c1b891012a5e52847e380af236558ce4e9820103fa28740fb89bd2e565cc48d489b7136626e4918882b091a1dec4d7914d2fe30f7411889b7136643c44d889b500d256c44dd92ef2b5650dc2d297f1063e0c5c4e4954f283258cc1ca95032ee15fc67f18651218946a64d989b9136a26dc415848d13aa46a44c997f128de51b6ae6946d1fb546a64ea89b513a62674bf8c9b7136643c44d889bb137201a491895b125ee54eca1584e50ef65b72a9dc82b23b6163c997953b2b564502bf7c99d13a94d6e329864b291951b6ad59436ae575cc4b959171137228744da946d2bba274aa36c201136e07f44dd972b03ee2874a36935b2fde26f4bf889b7136612348a689bb1372554cb2495ab0bfa573497791a90ef64b6a8d4c9b520ae5bec8d457f19366123431b877b25b55cae10081f7143a07f44dd946d26b626dc4d9882b091a5cacbf891230c6e1dec96d57f1936e26cc246914d13765fbc41589bd2b5617f42fd860125de581cbf885b50ac626ec45c912f2c7e26cc2d185992c0e12348a689b913922144397973b25024ad44d895170c4e4544bfc946724fe49c420791a8aa2f26cc9b1960713764b6c973924d0ca6268c8e1951722655cae4dd97ef1366272439789b7105612344de877b2e624b6c313863709ca137c8a6856f0ada158cb24972d0b4a1664b03954f2e5623dcbfd8fdf2802515c37b8f3b1f164ae2bfdc9c90b321694aa796070b461cbc8b8973b214e5fec95a88c7133a53ac4ea94af04623cdc79c94a0afdf26cc4db848d0c621dec96d535ba8da07f410091a5137626cc4dc89b7091a45348a8877b25b551b64d981f7137a51b47d0928f26b61e6c4e4535ba8da469410089b703fa26ec4d989b926b645c4415848d03ee26f450e9745149e25248a697ef22a216d4b9f5745ae8a274aa36c20103fa))) (q (ReplayFast.packedGroup 6 0x194c32895cd22aa4b6c9538fb71f563e7480451058c0e18244d989b70906137c4e995ab26ee50d44e5967f0ca244149a592daa607448c4e889b313a65cbcb1981f7137a454c4df8201136e4c2c4dd9303234a4534aa19517254e1a6487a95592b56272c42695cd10924d7ca22967f0c0e146ca3d554393a6268c4e55303a24627444d989d32e5e58cc4da806903ee26f48a989bf261626ec981942b2a864544a0f8257042e514c88e90f524e1514e4e98a5f28a643d49385303a24627444d989d32e5e58cc4da806903ee26f48a989bf261626ec981914d23fe454404b947b0c1259ac4e589a3254d5d96725960d25c24c4cbb25303a246274410089b303ee26f4b9789bb13a61a64b1989b500d245348a989bf2c6626dc4dd942d22a20834a3d92ef0c0e56ac4e595cd109259fca22572fae5e448c4e88201136e26ec2c689b123b607dc4de89b313a64c2ca4d89c7260639ec88e92f724e6272487a917b269646943d5806d04e648bc81084fb218a26d477c95031ed14c0e4e389d3261608044db89cb0b1a26c42c7858723b607dc4de89b30d3a1a54315861d0d3226d44df80692ae64a9c8d287a70f4a1e74bef89c9251e09cc8bf930306e63b0ca2695ab04ae060c0c491092c8602cc05880b50426025ca81966b05fe518c96b900b2ebe006c4eb94a529160b54142918100964a848b39436a5af271c139835125ae4a848c682d50086275a761c161041645349775303a72a4d8412b8217221155ce4d889b500d207dc4de8201136e271c87a88512746441c42495731392095c12681830312085cb3f900d04e650b476e946d204e3bcca81804b2d620bfc9818357231a464c7618ee71cea3bacb3d572f93a6268c4e5512393a64c2ca4d89c7224626dc509972f2f6e274c4dd91b30d2a1a644df913f229a4bba8d9d1db13a6447493989cb27461eac4da572f9366284c4e989bb2e5e26848d990572b3e137c4d8810d008e59944e497f920b546ce4dd942b0d324534977512393a626ec891972f236626c489097fb0d324c7497757fba1e226ca890d381090626caa8bc9b513a650ac93990572c8546ce4dd89d32616448cb9789a12366545c4e991210d32453497755179376274c98591232e5e26848d995170212046c4e5882721ea212442692711e42402c813900d2ff6255c3ce937b2b625d6c4de81f724415fee4e992730d3245349775517a366545c4e557f9a1ea489e3d392a6aa2f274c4d0972f137626ccb1989b52746448434c914d25dd46ce4e989a12b56284c4e58827288a46cc4de81f7292626ca8d9c9cb13a657349c287dd254d5cbe4dd8a1b227e5cba891c9d32616526c4dd91db0b1a163c4d891232366545c4cf89caaa2f16344d891db2a2e39ec88e92271395545e4e98699229a4bba8d9c9d31376093c50d913f137a46cc4df953d8c0a1a54a385227a44e5c12891c9cb104e448ca4989b2a24716344d889d3138e4c2c2c3858f2b56272c41391230d3a26d40348695137e267c12682571426476c0fb83c907620f2c1df89bd2a7a4df494e92a72c424cbc8ee91a525422754a5191ff1dce0f9ca81553d939656ac87a9211220e58c44e48f210292409ca9e900aa247274c4e5899f224239ec93990f5234a562cb1091612ee62442a4dd49b136546ce4dc89bb137e274c34a89bd0c0a474c7af947d235654dcad28ff9289a514c03485471369526ea9d89d1292620944e55711ab4a5c4289cd58f137158ce4dd869d09b250aa7cfd171115a50e2a9dd5eb1395403eaf589caa9a73ebc80452fd812e498a8e9d6070d464bbabfbc93929b55fc64e9891d24f14ad68008ffd25355d3e118974eaf17274c4de96072e664dccbc553579376161c9ab5559a4e2082c9775333937e1814999869323555026858801b20253b2e6e3915f1b915fd629d89bea6130e54a2157efa77e43748d4cc172b72301ab69cd2f1a86351469a96d31a515cae89394429f5b1b247d655eb84022f8c4db81f7137a4aecaf58b3d13664b0c86081fd1376566c2468c6b190a287497f8c19219a5314b9591a92fde5cc45b490c926122f5c5f88c112782318c63e91cd27a25fd48a68b9121a62f4c5f68c0d277e317c63c91cb279a4f2c76586cb19ca4f7c68b94090ef64b6aa01c9b3136e12344dd8c6b17c626f495d8b3d258643045b490c9229a2e448698bd317da3214acd8c1926122f5c5f88c0d277e317c63c91cb25fe57ac60893c118c631f486694c5239a4f449e693cb1d961b2c67293df1a2e50243bd92daa81326dc4de89b3091a20ac8a686cb2812168c2d2859f19ca30644dc959b21ce321497f861f0c564544aa9972d0c02221c4498dd52c0e385c70789a3133a4bd44e98e4913aa4b942b1831f046227246b089bf195a565c9e3902f1a2a34bca6494031a2640c49f193e918ea316c86c8c0717fe2ff4aac95a49d9726dc4d9848d229a48c44dd89b9137a3b2c30f862b09a613948a895532c9256ac2fe85fb0c0216942cc92ef2c0e4bd495a95cd2a9e5c244e952b5ac0e168c8d289b30ef61f8c2b1913b1f5e275480482311f821ee47df8fc3254e2764a4e831f1e724ad2765c9b7136612343bd92daafeb08040fe972b03ee26f4bfa8ecb136626dc91889bb1056143cbf8924d0b1e44bcbfb8ff322815fde41597f69d973b2c9a2c56d13653b2e0fb89bd2fea) (q (ReplayFast.packedGroup 6 0x43d4a3d8c1923b6161c2c6858f277e5654b5a8c5f216e301c63c90d92396316c9e38c75205e4fa468a93e32062344cb14908d0fb23722846d7e71a6e271c94a89af19ca31ac4dd959b2e9a43445f19551136e4aec5eb8bf118222cf44d992c321822da486490d317a62fb460690df18c631f48e693c927be345c60c93bf18be31e48e593c7205e34546978d43180e436462d8c7527d24f8c8188d131a5634fc6ad93ed262a53148e393b7299a435c84697072cfe40348979027286e402cad5944d1d6e375485897552082361c86393eb262e355ca6a8d3b24aa5b3c81656298b1e161c4de89b31396297423e848b0b8e16dc2e194192c52423476484f30d5e5cda846d7e71a6e3754a904ec9ae0e565c431900cac531f646e4502ba24640ac4df83dd13aa26744e55295a52a58a44d8502ba24640ac76483dd13aa26744e5502b87b627544ce89ca9d935edc4e881f7190a31ac4dd959b2e9a43441008be32aa226dc4de92bb17ae2fc46088b3d13664b0c860915316d243248698bd317da303486f8c6318fa473465693c9262a53149e886051baa4c0c7249123293634dc4e38ec928e651ec60c86cb09be4efc67289b118be4f7cb148c792056345c8e594cd278e40bc68a8d2f1a864234bf397b713a226cc4dd84df136258a40fb8c8518d6566c1008be32e9a43444db89bd25762f5c5f88b3d258643045b490c921a62f4c5f68c0d18324efc62f8c7923964f1c8178d1509a61394765959f20ae26d471b90e717fa49c4a4a8c0704ae042408d90d922a25a1476e89cb1c2e316c1fc831d1ac2267463a90d713aa4b949f483d92bca42f49f1900b216e40c4ac083510726344c69494432a3a0bfc9ed900727ca587c0578b4f23894236a4d8d37138e5edc4e889b3137607dc4de860522464c0c6ea9153195a3b24a3d84df136258a46428c6b2b365d34868820117c655444db92bb17ae2fc46088b3d258643045b490c921a62f4c5f68c0d21be318c63e91cd279251cc3658ce527be345c60c93bf18be31e48e593c7205e34546978d43262a53149e8902b299a567c4da8e4921ce4234a259269023645344e88f2120160d4481384df1362567c82b89b5137a18144db911922a25a1476e92ef1f5a0fe418e89c91d523afca6c89cb0726108ca2182ff200e02bc74f949d0bbe56942f3967f2a9e515413e941d00960a6cb2485a727e14236bf397b713a226cc26984e51d96137c4d8959f20ae26d40fb89bd040226dc71b95ab04ae060c0c4815d22a25a1476e89cb1c2e48ec18e89c91ac23a1c4ce90d713aa4b9485e908d1ab24fb4b508d291a7e35549f58d872eaa42dc70795e510fe3adc8479432ad4359bc94980a5200d42364db95272e0e4024b259021244a401a764d7e72f6e27440fb8c8518d626ecacd974d21a208045f19551136e26f495d8bd717e2304459e89b3258643045b490c921a62f4c5f68c0d21be318c63e91cd27924c54a6293d1136a38dc7248d37138e439c8ed85870b1a163c9ca9361183226c4ad5825704b6060c0c489cb1c2e057c79093bf2c5248ec672899d2b2a317c9e596b527be27549728c79180e345c85e91cb21b2533485b93c718b640bc63a8d1527d234bc9f18d432062344c6958d3f1ab641547648dc7211a5beca81966f1a4a34ec6ab90e52d414236bf38d2f1a8634ac69f8d5b20aa26c44db89c91ac24fb4a9097552e0e361cb3f912f201a4faca1b90271aae012c8058d3b1d6e3494846966f2a053b26bf389b1136a274469b89c71d923474b028d25077a5f2c76b82ff1a763fc480395031ac23b749e1976b1d8e352a764c9b1136a3b9c764950323fe3b7418e976b200d581620f8d5b20aa3c844da89d11a6e271c68e8d251a76355c872960528860fe4a168eab1d0e3b12b02d7e71ab6355c8729055247626dc8b383b906a23fc48ca900b1392358418e8eb727864facb838d87225e5d54a1b96af011e423a762d7e7083e26d44e889c72542510c762838307f2275c8ff8043011e4634b578a212eaa3584b025153937618143499676ab6b56d44d85303a2464c0c4e583fd07fe267c4c989d113aa454c9a65303a246526c4e589b32606095c2b393372e5e08044db83ff136626ec8a883fd22a626fc0fb89bd2726256c42690f12b6250ac8ed9572a72726d41ee89d5136e0ff41ff89bb2726161c9b093312a254e4e4da89b707fe26cc4dd915107ba27541f183e107fa271c9c98607266247fca168217292a5ef424189b10236540c014802b0212402c9b3c2ff06a25f76145918ca66301c403489c913624cc439897dca607448c1ff83fd266e272cb979153137e07dc4de89b3040226dc88c89bb26064d9c4da93952982187c88280691362120cbded7bd25b5441634c93690416453497754c1937650ac8a69150a6cf26ecb19869d26ce476c2c6944b29822722981c9bb260626d434e9676a60726ec9ca9393229a45428a9c1f7137a26cc4dd86950c0a454cb3b94711fc6476cacf825728955cbe88c89bb13a248848778827136e284c0fa89bd1366235446789d507ba26fc34a91290c0a563c97b89b528e24e8c27289690f3a4022891d14d13a6448c4e881f7137a5cbc8a98201136e26fc4d989bb260626c4878869909be51ec88289a31395441630489b3136e120c26f89d32616441497796070462272c4db89d32c92) (ReplayFast.packedGroup 6 0x26bc7db914d2875517e4d895432cf20e4c1ca900b28be401ab3cd6792719545e8a684d309ca4694398910513aa545c21d856f2875545e2b789c0af235f9c97f931519ca27040c181891c2e4a4c084811b02ba3064af28bfd2f2155ceab9959f137155ceab9905709b245348ff57f5969e5614bfa5573a29a55ca755ce17216d53be1c983512885429e4e389b7136251cca19964b22e2207c37f90a728ae231c13e94ef21415a96bf392ff2b36221c60c8e171c1e436485b8c5b18ea4fa49e7902f1a2a5a92aa1c38106ae09e41b8811b23615a96a908d1320624f8c9f08cad27ca56e4b52545f8212005cbc44f9d9096213c449888b25d155ce4dc95731f3a15bc4e089a913a20804af589c703ee26f48d289a313a60c5c26c90571dba26744ea843725de56aca2f831d063e07f463589b7167a1cc426f84e509a6060c0c48e172a86440c87d8ecd1d56545ca73873109ca137c82b85630a3615b4be254e79baa268c72489a91c6e26744e889d313aa10dc87392e5217a1cc427284d31d96158c28d856d29cd545e4e889d5086e43ec75591031d9a0c5c18e831f234a26c48ed858f0b0e48b48ee90072832408476f91672cfe4024a2186ff0816515c9b0827d25e15f164e889d3086e4bbcad589c7136e26c4a199435103e5ceca2b827d214253bc46397c528e65a5e8b890a6af8b4bbc4e081890306181430592df2f8a4bc2a73d7e725fe4c544e9831f1ac20c5c18e91a5136e4aec9618d37138e2f8c67284d916d2137c4d884e50c5650ccb2594351d9221fc40f973b2b2a49dca2b90b704fa306485094e7095a1a84a57869f20223ce429c8f352d422ffca338b4f202619fc6569696aa87274c21b83a9072a50e480381692459517e4db884b109e222c897851b286d59a64e9905f122a59a44df4f9d8ade55cc7ce945f2b3e26e29a5d171230d4aa621c89d4a8bf27443bf87311382136427284d320ae45348ff91a5220a1f8c4ea915f28be10e487d92ef224e284c954947ea8bf27444e98851115a4a9c87794d39f82534a7cecf9d2b3e26e27cec56f138255cc50e820103ee26f47ce95eb138e136427284d309be4534398905723fe3b74a2f91a5063a0c5c8ed910513aa48b480383950a3a43ec19687e2a45b26c474f922ca34709dc8d1545f936e1cc482b92ef23fe56ac8d291050a3a146c3f194331d92592c8af881f1096517c8ee92d09f3b26dc39889d310a21e9c7ce927928de18dc45c851b2c9244bc7fd92d09f3b26dc4e0862b0c624a9c8a6851b25de5cb4b2495ab24f6207c7fd912e9f572c949f755738ade55ca774cee9254155ceab98fb7234a45348a889b89f6f27047db914d28913ede39884e509a64cc44e989a3220a275421d89d12bb226e2882d13b298314743f15331887210f44ea89d1133a44ec3bf87e2aae74534a1d5393808e506ab97c439087a27544ce93a8a66f0c7c923534da1ea416a762c9b104f2044ca0d4ec793aa1ac446e948c9d0b5f9c6978d2b1a8a35649f690552eaa54846c397db1d095dae8999008a7234e4487e4eed9dda421276bc77924015f2e6ea960d2f1d5cd6b9a8bcaac0b34ecbc7d7e72f1d3eb64dc807126d15d76bae89baa4d327040fd818528914716adc89b8a68726f44ea95af0d624d0c89d551da1a24c54acd92ff2fce2f5c5f88c0b277e317c63c91cb218243248698bd317da301c86c8c5b18ea4fa49e7902f1a2a26fc657958527c64fbc81890c71a264c5c69594d51a7e49546ad93e520aa4f6c8168d3b2f1f355cbc75295937e02b49095795929a577aaa8d2c328c226f2b68d0d1219a4124acd92ff2fce303c9e08c6318fa530c9ee93b717ca2f645f88c0b277e317c63c93d327924f7c68b94cd219e2fb460390d918b631d49ea93c7205e34546978d43136e5b449f190311a2634ac69f8d5b20aa554469297031a765e52b68d59b2da1414621d877f28fd414e82989bca33341049f790b5169e2d348cc8e9f20a226d2aa8d0d120924334bf392ff2b36531460793c118c631f49ee93b729962f945ec8bf118164efc62f8c7927a64f249ef8d171a5a350c86b89b7219e2fb460390d918b631d49ea93c7205e34546948d3f1ab64fb4baa8d8727d6355c69d8d251a2640c49f196d1a7d24f9c64292552b264c5ca6a5693ad26271a866d04918324332824d0d120922f5cb6889bd2aa2564c5f156d1a1a241245eb95512f3f4aec5f2559bab365e7c4dd52ffa5fe271cb68929513913b267e98fcd136e44bcb244eb788764a744b989d4a11b476cb585629937201b488d50d1a1a24c568a68b90a937430486490cb16ce56149f75123a24640ac1fd89bb1366526c8a69150ae9b012c9129535aa6a506a8cdd7e71a6e34bc6a189c71376566c63594cf2a42344c6ac903127da4f8cbaa93e91b0e31d49f58c5b1aaa436469f8c071a522ffc5fe958123355aeebf389bb2b3631ac60390dd18be31e48e593c7205e3454a908d1320624f8ca6a93e921b65aeaa4dd49b1a6e448c81589cb135e33944e3837513924a544ce89d507ba32b4bdb89d103ee32144dd959b18d65d34868820117c655444db89bd25762f5c5f88c11262a53148e393b7167a26cc96190c1137e454c5b490c921a62f4c5f68c0d21be318c63e91cd27924f7c68b94cd136a01a430293031c9238dc87392e5217a358470b836d06e2)))) (q (q (ReplayFast.packedGroup 6 0x5b4686396d0a82f2c9427f8b26af433bdc77e97a0a15f40c4a2951d7a7f208c48eb500398d64304864931521a22fc4aac8bd317da303486f94e718fa43348e693d1276e26fc65795852b724f249f793df218e5e4498b94cd2d755f5ebfa8b4ca823470486c8e7b18ea4fa49e7902f214e3a14a299031295f4f8c9f08cad27ca56e4856d4d524a93ece0fb839722e55e26bc489b0a2a301a4a255403937a2454bd25311a05a3504bcd8d552f1a354477993d921724d7c6ec93131bae385c9885573aaa6271abd2d009251e5e92aedd5db1352268c4d789d113a6270421e914d2ae60804a1e8185137155ce4dc95db135e2704ab9899d13aa08c44df96070472143cb9b91c31fde26f44db85992a9e167c2d189a313a6415c26c84df13624534b42856d0ac61f7c28d851d280618144d489d1087a1cc427284d300d2454476e8317063a3ecc7cb853b2ac242b4a50927711da3ce4a7594ae9f6726c40348edd136e16642cf89d32d0a26fc30289d5201240847d997932822401cbeb94a1200659fc857912f282e24cc2c7922d29da3edcafc81b729b651cc0b185e91fbe3ce4a005403abb626a471b89a31c9226744d789c113a6274421e90e725ca42f4ab989d5047226f49618231195a26fcb038ce509ca134c7658dd509be26c426c90570c6618ac31889b900d2453428d850f0fb21f7c2b1856d23fe3b74b4291c32e6e0c5c18e8d6128060614965540396d22cf486090c9262a43446428c6b219a471c9db8c19137226f421e89b1136e2f8ca0192bb0b46167c5f889c71a6e2f4cacb95592a862fb49e08c0d29ce4efc63e97c5239a31e49e491cb27be4f1cbc8902f299a429ca6790092ac25fd429d946927de24b433b90c72c962ffc98b8c072d49533e6978d431ab24fb4a6789b100d240847d990071a3e48b469481091a7e57946aa93eb1de65f9c7554ee593a208043bd87830a26271c772912723855bce11c89bd20124a3cb7955dbabb6567c4dc55dbabb61cc4ab984d909ca134c82b912313aa494c8cd8231047226fc4de8605229a147428791ff1dba4bd48d287e31f5e402429d8fc123b1466e2b789c0abb7576c4dc57a591ba4bd2aedc6310c3e1cc4ab984df1362136427284d300d2448c4ea92532bb615bc4e08231047226fc4de97a5136e04340c2905b289a0dc48cd89d12926413473b877f103642543f191011f825d528cdc9c1136e0614100914d23e55e9626984e509b2137c4d8806922462754ab995db0ade270431890d32f4a0614100914d23e5434e4e8882729255e968a684d309ca136426f89b100d2448c4ea95732bb65e941ed83d92232415c2b789c1046226fc11c89bd143e494c30f862b0e6247fc76e9685234a0fe41fd831d21a6554c8cd89c728be09349b4851d0a36143c3f1964b25ea3ebc2f390092eab3f0ca4e545f938247ccbec945eaf4b453426984e509b2137c4d8806922462754ab990572bb615bc4e08231137e08e44de8a1f24a6187c315873123fe3b74b4291a521a6466cbd2851b2c96217496857a5a34a1cc428e850f0fc64bd48af97a4a33726f4425884f2c9644bc8cd50d3937a26fc30f862b0e6213942698a490c02434c2cc85a52a9e147428785630fc64bd47d790090a761ee47df8fc1293a4ae479c9276a1a750c48cdc5112e6d576e4e9856f0d2a576c4e052ffa5fe466ab5dd2ff2d755e6e97f979aa62b4c5486957e7afce5d529e1d7e727855bf6bf396fcad535f9cb545521afce5482acdd59b262a4bfc9eb5177ab364c548bb51c9a62a47229ddd31527754c3698a930ca7634c549d850c7a62a431a9e5d2ff279553de97f94f6a0b35f9c82c50bbab364c5485d502da5fe40b2a68d7e729a14c3e98a930ea76b566c98a93b4a76f4bfc9db5255ab364952866d0cd2b365312a61d59b219a530a73dd59b18b5514e97f8d12a6bf5f9c6c25049a092303a868d0d117b155668248c10af8b566c62f54e7ab36318a853d2ff1a295e4697f8d169de75f9c6c355ebafce36227ced0d117ad3ede8b8838528e5545e70b95c0aae755ccacf89b8aae726e4ab9951713a226a47db84d309ca136489189d514721dfc8a6851b0ade4bbc4e097d9030a4e0442589b70b0e18dc8c451238e62415c88291a5229a47faa8bd5172b3e26e2b02cd3f1a4a356cb0254b3a29a15bca1d551789b2415ca8b914d23fd468e18091a29f6f274c3d38fb6aa2f26e4ab984e509a6136426f89b12a2e52cc4d7899d134627044ea89d3143a08040fb81fd07ba26f489189bf0c0a18c431b8f9d229a26bc4e081f7133a27544d189d307ba32b40fe8c6b2bd634dc1008be3137a26dc95d8b691de60c74aa88b3d135238dc7248a1d21ce4b9485e89c7063e35848d287311d96375482b8edd25de56acbc890072042402428d90a6a9674534a8b9573234a3edc26984e50e6244144ea856f138208044db8a3925de56aca5988270a365952a59c4d309ca4694398910513aa55cc7db8a3909be0f74a8b94b3137a15bc97795ab09b2415c76e89c1040226dc95d81fd18d657ac69b89c717c62cf4779831d2aa20c7c6b083ff1c9232b41fc92e325ca3b2c6ea8b691c6e42f428d965522ce5e44803930985fe4c22bc8c9b12c3e029405780ab245a2d3cbc85655a6fa4e1cb2a9436a96707dca594fb793a64c2c42892790c624a9aa8bd1a52a2e) (q (ReplayFast.packedGroup 6 0x137c4d895db1392136482b900f13a64534b42500f89a6415c26c95db09be403c27292172ed23b94a3489d52276187c31589cb2c0e1a54b0e89bf0456500cbd292510f3a441428d8881111250caa34c9b1139208c44df869513a64534b424ee5a0ae1364aed89c909be26c477289d3229a5a12772d05709b2576c4e484df13623b948a696849dcb453426f84d309ca1364aed976913963b944ea961d136e415c4e489b100d647fca349652ac3b27248a689b100d6415c8ff9653234a44143999267138e09cc023941d21e63a7cb204ee5a0ae1364aed89c909be26c477289d3229a5a12772d05709b2576c4e484df13623b948a696849dcb453482b84e509b2576c4e49217201e5da44e58ee5137208c44df8239137a1814b0396532c865874bc595cd22893b96807843b20ae1364aed89c909be26c40359769242e26dc1008ee5269a3cba772d1a5229a47fa797c239137a274c27284d328de49e479793731dca5bcc94787e32386499c8939172a8d3576c4e4831b234a5da490b900f2c0e13942699469137e245cb1186272356442cb345469abb6272418d91a509a6139489d9769201e485c11580b524c6408480492b1122a51a49398ff70c4e22e4b94850f2e91509e8a6856f28795e2ebc59278aed3576c4e484df1362136482b89cb1346274c8a69684a45b14ecb34d6152f25403e2b789c09d8f3b1c804521789be26c4aed89c909b2415c90b89d3229a5a1290bd2171396403cb34862b0d3226e491689b7104e5cb68a6851b27025cb41e39448a45b08049165669acd2485c82b84d309ca272c3bf899f115a5da44db8827122226e4a13914d2c85509ea37942724e62134a69851b0fc622549c395f5286d5da6bb4900eaf875f0c4df500f8ade2702919c91d2465485e26f89b12bb6272403584d920ae485c8a691fea847274c3ce9422a42f576c4e49217201e460450e89cb087a274c34c89a309a6139421d89d5137248b434a89bf0c6218ac8d2831b220a146ca3980c524c6512481095ab201250cc48a888d254d51ce82b84df2bb627244d8806b09b24c92916c185229a51228c0c4df13621364aed91811392415c4e9914d2d093f1e3869468a303576c4e484d920ae26e48c0914d2df5457e8af8fc6a303137c4d895db139201ac26c9057230245348ff5181a42e403c31595db13921a644dc89cb288e268c34a89bf0c62139426991a50636460491680c524c650ec81081f7201226f428d964b1092246c953522d89be26c426c95db139201ac82b914d1db9508e48a92a6a30326dc8a697f8a88f08040c29446a01f576c4e484d920ae26e4807914d2df559a6aed89c91372415c26c914d2df5403e90b89b920ae274c4e59769201e10ec4ea96692302508c8a69642a84743d44e995db1392268c26f89b100d613942699057220a1ccc44689c7267a508c28d943323b618dc91692732c822454b0a5423abb6272426f89b100d6136482b9324acd3134caed89c909ca10ec4ea89b713a6268c26f89b100d6136482b918127ea271c13993252cd24534b215669a4f251bcb3491710636508a992d14d1db9460650e89b72b5617f48a69448a01f453482b92171372576c4e489d309be26c44e59769136e403c4e389a300d6136427284d323fe594cb2197f9230243d442692c110924c948b892730a3651cc8ed858726c248b4b3f900d2c8250dca3685a9204226f480481f712423bb410789bea8e75cf4a39532593a6576c4e4831b09be26c44e389a300d613942699057264a26fcb3d91db0c6e48b4939964112425852b3dc849136e268c27284d32cf6459c446967f220a5d2c4ea8fb3137a146cb255325a1ea137c4d895db1392271c13989b709ca134c0589263014e0bfc992967b23b64e549b0916d0312060c96b9114a64b459c4469443220a4c92b3dc51b2865460690b89b909be26c4aed89c913a6272cbb489b72ff2415c26c806b23fe0c6c18a96432ca6403c4e3827313461394269927928de59a48b8863711724604b3d9263200e26fc74f97f123665072bfcd5ab0bfa4bba807d00f229a15bca1d5769abb627244dc84df1362272c4d1806b09ca134c82b810d2a12271c399976908762754882914d2c855da64dc818504025da4a23573d936e50cca1a8f772cfd3f1e4ea83dd1f8d59ee810967b2e7a40228d9c04b2c9559ee810839505fe4024a21891b22ce4ba2a11c301284546064e489d3134626f40fb806b13aa0e5cb3c917128de46948a691feaa2f545c4e554a5a30628dc92e575f937204349cf4ec3964a4bb4593550f86de0dcca874f6997fe052c5fe52178ade2702aedd5db13953ebea6a903124aa514c9f28d2b27b63eba744cefb1a954b4e81292d2af1f34bc6a18d2b1a7e356c86b8e852f1e352c69d8e892d423492774c9c705fe3ba490b54c593aa2654ba853d789e64bd2a2fc4f325715d0685c93132e8153064ca913b29815d5681894531a56466a73bce7b21b2436c60b95b929a9476685e8e85216d3ebe6a2919aa16326c480990b1002200544eb519ba05a3504bcd91239ab6448aa04d409136155ae4de956b2011448e82a978eafeb2d3496597f52c295d86bb09038ab3f5fd480457a5af4a26f2755d3d926bd5cde97a8fef2e6d5a9681790a6a99f2ffcad28bfca5972d3cbc98b4c9f6f436473d54eda7de431aba5c5872e95) (ReplayFast.packedGroup 6 0x28f42688ecb1fde55fc8de9451274626f4642825d26464aec96196f511aa4dc4b218be31f3a43049838fd317e24324beb95952ab24c549f790b727822f4c86394e717da4c5c63e8c0d238247349df90d927a25f14b638e7b276e31e49ef8c7523965e449f493cf205e429c69794c91f5e56e4a6a925527ca4f8481894531a5635148cd93db276a32bc9d7821508ae1164b2996629f5f26fc65694cf27c63eba7f7c9d1104e1dfc9108fa9136213447658a3d2bb626ec59e8ce513a622a4a3f92e325ca391c71a90bd1baa275463690cd23b6042c08b810717c65924af296b51fde3c6c85b9049137a32149e092bb258623547ed93710b46539c7ce90c122f64c1c63e8bf12192246cbeb8563239a302c98a927927de4f449df8bd3218e4edcbe296c717da4c5c63c93df180e53548e5979121b2495473d93e518ea4fa49e793e1205e40c485394531a5e34aca648d4523364f6c9da8caf195a4ebc85a8679089a27643858fec9e37576c4dd81ef229a5122b0ccf1713aa272ca3990ed137256ac21c89d3087627444138f0913661dfc91088a91f5245c4a3f95db1376415cb0c811500d25c7c9628f1b2afe514412e8eb5137a4a1c76e96f511aa3bd47508e87041e26fc84d95a5034e06a4a7094e502aa3a4c8c780bca1db3c5c4ea843913a610ec4e889cb28e6209c78489b30efe4884454917128fe576c4dd90571372482cabf91bd28a226f412c825d2646504c9d192c72b6e4df4398872b13924cb403896a321024d9432f865b0b4644bcba38ffb0ac6594c4ec944d041e43b27d5d4f521924c545e990cf1792431c0e88faa9fef3fdc9f454abae0e3a127a8c9bb076e0f1c413920b23754c7e1db83c72e3d5b8e45496e29e2f26cc2b789c0aa1f41249e094e718fa43348e693d1276e3e74a7a90c9262a2f4c5f98c0b277e5f1463c91cb278e40bc8538d2f29922fb460390d91cf631d49f493e32062514c6958e851a8a466c9ed93e524aa535498b90c727de2c9459385050a0e565a7a9c91310924a9ab0dc9bd119e534cb0d903d1ea644ec946885713953af6058814d29513c7610b9184a9a7534c4e5573582a65cd2a60c9bb022e0e3c8dd52bd93a60c7c03892d9283e460c7438f211dfa4af2941c9d120125d6c941510f93765864200971ea2435ec44e45787a53a5744a1993871ff63fac2c9900cadc7208c42a96e2a2a326e408a9150acc7598c4e45217a18e485abcbc9d32f2e51ba784d4d313955dce29d9576a6df4df48a09387286e3fcc426936eabeb58943ed937cafeb5c84bfa531d936e27040fd818524d2074cb935473a8e6270498e89cb087a274421c89d5133257d44dd9057136e5dcc0fd89b902165a349d6818508024e7cb0c89c9136250a4784879b13665e1c9834f0993aa26643f187bb0f7e4c1c4d9531da8e6270498e89cb29a64b8c21d89d52c1a375470b8e4713a657d44dd89b703f6339463690cd17ca415c4dc8c1902165a349d6818521260ecc1db838b07125c64a098e372b8226cc7849585249656e44de8c8520924b0c9e094e718fa47349e893b72242095459e949b27de4c548688bf118164efcbe296c718f24f7c8e5979122fa3a9c80c92a70a9e32bc9858b69278e431c81790cf214e2fb46978c072992436473d8c7527d24f8c81894531a5635148cd93db27ca4954a6a9317179657dc887814f2226030ca53517d9372415c8d285510f4e2724038917d283d44864dd89c113720614b8c81fb20ae042c84991212892590c2a78203040a4b14b2989b113921344270873129813c264db89b9030a521c75994831ce2508c4e99057137e58948d285512c861e9c07780f1139201c4a0f944d28963c247508e871eba3c7475e950f221e3c5c4eb89bd21361ac40d381a924de5374a7288dd017a45ec983931f1dee3d44a5590970576522298ec9cb2bea26eca3989c1136e07ec82b89b90216424c0c293ad263a153c4e989d113425c644d9937b2c4a26fc0c689bd2752275450f914d24d14dee4dc914d1f4646944db89c1030a07ec9d6810b13a2415c9349287249e26c44e484d10f3e54148049727209a074c4de531d93a651cc4e889a12bea26dc4dc931d139626ec4e081fb20ae06149d689d32e3244744d98917137e492c9d489bca63b57d44dd9473138226dc0fd89b9030a275450f914d28915fee5e5940f179144864dd81ff2d1a590c75351b3902645027d9d0c9262959ee5b493b4ad7b4304b5e524384de490aa39c56f136546068be8edcacc359849e14f4f93aa3d3cb0455f5abb626caa76d4ed262d534ea6989a313a5534e4d689d1087a26bc4e05729980e3fde7db8c74a5b34b644dc566986e60dbc92f5173a18e2d3c9f74f2f93720d4c1ac91b72959430e4e9879d21854d3682b91db148656d276bced713a145164449250af2f46943d391ff2f2e2722bc5d13b2c3b2754928948f122a51a646e90089dcb46943f15769ad5e406c7655139a2724f6a90bd317227342b49f25509a62a5af686490cb16d25af49f75071a7d63bca807d0c7262d576e82b84df1362576c4e4806b201e274483886310efe272c4d495452442271c41389b72a1204344dc507189be26c4aed89c900d6136482b9071063e45348ff5071a01e274426f89b12bb62724035905713a622b44e5899f2a8a271c3bf9071104e26dc89c9508a01f))) (q (ReplayFast.packedGroup 6 0x4552be8c9cb0e665f42851cfdf22e23e9485194f321493ade52392daacb325c452387e2a6032f2c5e485af2601568e04d95a2af2f13fc80455f5a9a61dfc9104eb99b8e37243e587c513b1587680f9145964a2c9ca0b84f1201145f63eb8dc8a55f158c95789d89fef301c7fb8faea20b1f5c93e4fa9936e209c90455e99eba57a2a39cce520924f04a738c6d18fa3e745f88c0b277e5f1463c93d3195e4f249ef979123964f1c81790a71a5e350ca6193d1276e53345b48b3d2a39567e5a697212b3d55fe80794d4a53f2cf494f51818906176c96d85631e664fdab85c9d5124e275435892acae0744eca4754f3a9e6232282ac76d2c1d435e86b90552e063562b15d62b20122c942848b26a2cb5d6c8b2557593a21e14aba5763acfe4a729eccc071f6d5e36816979b1a82355c6a8978d27b23bcc9af97629f475f848f850ed873651028d9c9cb0e6646caa95c4f92a554eb63cd87a32011443eaf2901d2b29583e3d2960e9e2f3c5c8878a1d29a626ccaed89bb20ae4eb4ad589b921da136c2708fa313620454034971f2e1640644df914d230143b64d98f1721da534c887843b143a10f44e989cb2afe26f49d694730bfa26e482b8fa909a244148a696429f5326cc78b90ed29a6443c21d8a1d087a274c4e5957f137a4eb4a3985fd13723ea4aed89bb20ae26c408a806921265c2ca099423251e5d242dd851d137a274c4dc8fa928464a3cad595db20ae45f42679145137e58948d290c4a28b45348c0517dabb626ec82b9093282656ac4de97a5220a1ac48be89be9f53576c8b8971f136213447d49105126e4512882d13b2b564414444914d2c3a581ca2453adaafe26f478b910f139610f44e98a1d087643b4a6989b32bb626eca39905713724eb475c84d7147a134427095f528465b6cb26964b030a042c8499413229a5e94ae39796abeb26cc75c8a3d137255fc4de8f17221e272c21e89d32bb626eca39970b2b9a476c08596489d7351cc4d995db13763c5c87694d3221e10ec50e843d13a6272cabf89bd13724eb482b89b1022a01a4b8f90932e160ed41d9838928264fd4b6d89c72f123ae475195f509b63e8c953851b2cb2592c75b85b90a1e5d2275bd4d3253a3adc4b5850f25e95966aed89bb13625c7c80c89bf00d2045482b8185229a4602afad423136226f44e5928f2e9216649a797b12cfe419c4e4804b13d657d44df917f201643dcb20851d218957d6afa9625234a43129d6d5db137645c47d493ad2cb25c7c4d88a3d09a2592c89d972d9226215c93e56db9396274c4898857259e597c7a9524baca60814a24557f9e2e443c4e5843d143a10ec87694d3136651ccabf85fd1372492cb6d84e109a2274caed89bb20ae5cb4a11930720424514985891727f226fc0c690fd07164e728a2d14d22895b6ea3989b31e2e43b4a69910f087a10ec50e89cb2afe492c4dc89d32bb626ec82b89b1022a45e4b8589bf2c4a4534b21524babb6415c4dd89b90bfa274c8b88fa921fa5c7c0c689b1137e134448b914d228b44ecad590572c865124882960722895cb68a692c0aaff51cc78b910f139655fc40f89b9143a43b4a6989b32bb626ec82b972d137e45e40c6822b2496476c08a90fd136228f4b6d907f28695cb64d98f1721da534c887843b143a10f44e989cb2e5a26e4abf9473102a207c9bc95db1376415cb6d9625229a590a9bcd5db1376415c8b88fa9214a43f49bc971f118a06340c889b1208e26fc2688917229a44ec82b9643220a1cc444089c924fa4a1492790ab20425902b6dd14d258155fe4dc8f17221e10f4a6989b32bb626ec82b920b2afe45e48b889bf2e164df43ee9624ae173c5c88789cb087a274ca6989b32bb626ec960825f274541fe0c68389074e45c44e5843d13a6287421d94d320fe585c4898857259e3d4cb2f970aae5b3c5c88789cb087a274c50e843b21da534c4d995db137651cc82b83b70efe209c87e972d137a233cb6d89111f5215bc9a189bf2c36581c7a895ab229a51227a8c9cb20ae3d444dc572d9366576c4dd8f1720ae443c50e83b728e659644e5843d13a610ec87694d313723d4498f89b109a2138489d972d11ee2334804917b28462254882572d8bfa209cbf1972ca21f272ca39910f137a274487688cf1366534c413877f28fd4256a6694109e13504cab7510f9396443c78b89b313723c24a3990ed29a617f44e888272bb626ec0f7905721a645c47d490632e3e06344d889bf09a2245c84a55ed93a21dacaf65095ab5627443bf913b28fe23348bd910511124534a24960704724942887cf171366576c4dd81ef13723c24ad5947313a243b4a69905713a610e44e588270efe434ca3f939b221e3ea4466937921fa26c4983818d032213444df8929212a27241ba96fb00e203bc992853b257942564e590950e624cc2784c9b313a21dfca398f09137a274487694d320de209c4e54f09936627443bf89b91366576c82b89bb1e2e07bc784947313a2534c8de8827139546f64e89221241646f2784c9b328e62744a6995db13763c5c82b89d31396209c3bf91b5273626f4abf920b137143b62a489b32bb626ec78b89d5143e43b4ad59473139617f459e8c19137233942fd86010872274c21d89d1104e3c243bf922111523ea48b8947f25c64b947238e35217a375470b8c6d219a415c5b496191362) (q (ReplayFast.packedGroup 6 0x50c4b0b91ef138226ec4de81ef2e1a581c4ea89bf122e453445588a9190e3394a698dd52c1a159c95188f72ea247ec7aa9365293947be4de809b03564bb48f752a398da26e4b5a8ec32d7253d45b490c9262a2f4c5f68c0721b239ec63a93e9219a32b48e393b720924f04a738c7d239a4f249ef97911f3a2fc460593bf2f8a31e48e593c7205e429c69794c913aa45c4a6990fd2df607547238b2529da4a8aab4d51b22e226e44dd89bd138207bcaaf971f1d86042cab492970efe26e44e081852e3222a44d88483137a3c5c96d914d24d25adc80889c913aa534c8ac4f4b904e26c4963937d10ce21a442b91f11e965934b9285daa2b3209c4d884830e621e9c968937d2f0a47c42e287bb22b140464e089b9229a49a411a96071ec606144dc807113aa26fc48b94132e32042c45588a9104e534cadb901111ee4a6c8aa975110d247c489b84ed293a54542f0944ca02326e4b8c94d3104e56dc03889d5137e245ca09810b115622a478b947f11965c54889944d08823bfc78095a5088654bca4e94e112a244dc0aa92512f0a404442b88892c9a4602a8dc9c113aa3b0c41389b922e226ec4de81ef2e3e26c424194d3229a546c78a95ab2af64b0494e4f15937a2754a8d89bb1d8627040f789b922e25c7c4d8882713a61dfc2418f17229a3c542b185670ada3adca69843d28fe57b4a2492c1045626fc75989c90e624b449be896b12ee1f8c7d0879b2dae4024a958f591eae4fdca4e95710bba164cb444eb3a9a63b0c413877f2692274c4dc917113765c7c4d88483137a01c418f83752df650b48c1809b1dfa563475989bd23b6045c0d5943123de48f479092d8aa3726ec76189c103de26e48b8971f1362209c4e9877f09063c5c8a68eb729a610f4a3f95ed021606149608eb313921cc4968937d12ee17143f195710f363d5ca8d4eb3a73e274a78ad4d3138210f43bf947f2c0e25e4a2495ab25824b1abc0d41328a13e467c895a8aa234fb4af55343a7be5e42876c9d106a643b2823d3ef201e5042761cec3208d5666a959598a7fb4f1c81790a72382436473d8c7527d24f8c81894531a5643348e393b71a5e5324a089311216e4f6c7078e0d27ca219492a94cf29a95b5e4e896d7226e2334af68883131d4a8e70b89cb1c6a274497195c125464ff47d75047938215bc4d94ec3937226ec4db818503f63b0c4ea8a1f229a535ca244ec3937626e48b889b7021607ec8dd926b2e3e26c4761904729a606149a189b31e2e544421d91a120fe15bca6992e31c8e10ec71b9517139626e44dd89b7021626cc0c281fb2e3e26c48d089d3258646ec9a1809124d62cf46729781229a5124b038f15139235843988eb3138e1dec9d2971d289a459c1018eb52be2520c84d8e911d1a069ca6f804e9d67274c3d389cb0e62581c642960d1baa10eca6989bb137226dc0858185268602440fd8c1917ca31b4866835d2e4e520c7598ec11ce20134a4d82072d7a4184656909b262a2da48e381a7233a43449db94dd04962fc412395591d1e3aa49e09099169a539c85a8c7d261a4eec8e68bed23824f2460690d921ba4f7c73d97c52f2231d463c93e923964f3c9f1902f2062429ca298d2f1a5653246a2919b28224f6cb8393e524aa53548e48bff17fa2f2cba9815325a5526e4dd89b7021606140fd97271d82306463689bf195e5614adc949b045e080c9f79315289a019406b93a525262da469b96d09e2b26cc4d891a113a626dc4dc94d300e2444ca268f0306a6080caf89483290e26fc84d8e911d1a3aa478a81a722125104a6f9061009e50b417f9640af0326e44db81d9229a49a2a88c9d3282626dc0fd89b9030a26cc08594d313a2233c45488ab139655d44e3972703b65444354956f2f025c5c27791f1122644ec94655119372274446789b313a626dc0fd818529a61dfc837916720765444277928f229a44ec95889152892571c50f9154a08f534c4dc89b7021606149a1941303f626cc8b8843d08725c544e889cb13aa2724467877f208e50a4a82906d2e4e459c7eb94d7229a5124b03926f2c5a5c5ca079379256a0dc48d8904f04f65162761c9bb13663b0c4ea8a1f0ade26dc4dc914d24d13b0e4db89b91376042c8b889bd2ad226fca69818503f646ec9a1971f136249ac4d9904713a6245c76193ab222627249908691229a4c74a2489c703a61decb00511380e2512c1b99112ac374fa47d74ec3936e26e44dd810b22e226f4ab48cad190e31b460c8be52b263e745f895592782539c63e91cd279226fc59e89b303f646ec04d926b2e3e26c482389d313a222ac76196bd262a2f4c5f68c0d277e5f1463c91cb278e40d4bc897f527de22a471a89171c8e43348e393cb29a606149a192e32c1a586c348869719ca2da481790c7214e4c5c69791c12992436473d8c7527d2272c7a8914d263a5124ae389c7143e4a8c3999517293e217c6ea8faeac035804b8e4f51a9a626e44db810b030a4d0cbe889c7229a4c72b0dc9bf13a6245ca0989b7137206140859321139201c4a26944b06e654bcb0386a5229a49a2823c43d208d4d0e87a92c12157033ca25504793a226dc0fd89b9030a26cc085971513962724a829727024e4de4067856f26394de6a2583712225448e69d9122ad375a6c4d8507f93aa274c4d988f711563adc277928f229a44ec95889152b8e) (ReplayFast.packedGroup 6 0x2874aaf93292e3e10ec4ea8f171392428c03896ad2cb60bfc792810b030a49a4876926b0406402c1b781789e4b274417f89b10906272c7929167288250941cd89bd201640a4b25555f9366546c4e889c113963b0caaf85fb0c0226e48b88a1d2e3e26c421e89d308762754a698f1709064a6442887a70e624b444338fe12ae2291c2b187e3274247c47ef88b7256644ec79a844527ed4a664df955f2532546c4e889c113963b0c2fd8601087a274c21d89d5122e26e48b889bb143a5c7c4d894d3229a5e54ab492d1264e3f867f096e8a64f546c4e8843b13aa272ca69843d13a626ec8a697951d864b444338563148e26e48b88a1d2e3e26c424189bf122e3c5c9938fdf1f4a47c485293a1118e50bca7594b10bba3cdca4e94990c362544b6e5327aa3627448a68ec30ac6291c4dc9171143a5c7c4d884831e2e4acc9938f351e5955a644495689e5b534ca8d89d1087a274c4dd9795137245c450e971f13623b0c241843b13aa272c78b92d127ee3cb496d5299ab56546c4e889c10876275450e86b9229a5122aafc9b3137245c4a8d89d113822874b8f89b1087a274c21d89d513963b0ca698f170906557c42897b10e62162496895710896111c2b1856d27ed557e4dd8ec32a3627444e092e12abe10f44e994d321464534bca929913723b0ca8d89d1138210ec50e843d139645c4b8f89b109063f5c4e989d5137e245ca698f1728be16248f8934f0fae4942a2fceb713aa245c4e5932725663cb479a85630ada4fdcab4927aa5332704a8d89bb229a3b0c97090a31392557c4df89b922e226eca8d89d113822874b8f8f1713623b0c24194d30876275421e89d32f2a272c94e88572c9a4c9c9598f3510ce56dc94c8eb728be176a94cc9b922e226eca8d89d113822874b8f89b11d86120c78b94d30876275421e89d32f2a272c94e886b26fa4b844e38917137a158c3eb8f2522aa042c0c2926906ba4a5c893911303a6510494c93f0aa7344eca9c555f936626fca8d89d1138210ec4ea86b70d6a26e48b88a1d2e3e26c421e89d313963b0ca698f170906557c42897b10e621624968957110ce15b49d0555f93763b0ca8d89d113824b8469b89c7137245c450e971f1362120c6728cad18da433421d89d5137e1ac464391c7276e26f4aaf86b70d72385c71b843d1c8e534c97189cb2b82274c5b48f171392358c85196ad229a5e549348be31e4a3f5cb5a96b920923e7460c8bf12782302ca7393bf18fa5f148e68c792792472c9ef93c72f2240bca6690a72dfa514c81893e327d231d473d90d9180e2fb45e99315167a5af2792c9b113964a74adb88572c9a4c9c9598f251e6a4fdab5ed0c92d7a53d45928b27282e2d3c5a680a32b3e407cbc952e1a9a64fd48a692c0aec35d84970551b936615bc4d9951b139544ae4ea84ef251e44ec895551b9d862704a8d90811c8e274c67289bb1372534c97188272bfe10ec8288e171c6a23d446792e5217a41fc0f7825904ba4c8c64297950ac656dc885932d090612344e489b1138e1cc43d3811500d2025402592d126fa5e14a0d85fb1f1e09f49ba94571e765002885cec325763e745f18bf12ab24b0c59e90c111a6235447a8827115622a48b88c6d219a26e44dd94d31e2e3adc27786550cbe197494797c70ace45eca1b97d723b62da460c85fb27de432486393c1262a433c98b94e717da470463e8c0d21ba43648e697c52d8e39ec9e88c7927964f7c63a91cb2f224fa49e7902f214e34bca648ecb00d2025496294511dba083c88589bf14a65c42765d2bb1f3a2fc49618b3d2182432498a93ef218e433c5f68c0d262e470486e97c518f2472c86c8e7b18ea4fa49e7902f214e13bc76584f71baa26c42c49595216e3ebcadc94d524aa4f949f0903128a634ac6a2919b276a4ebc85a844d1ed64abc3959784a0ff3b0c41389c129a657fc8288a1f2a3645c44dc8f172e3e26c4241907f229a5124ad595d10cbe3ada83fc9bb229a49a2affc77f13aa3b0c41389c12a3626e44dd91d1263e26c44dc882713aa474450e83c1207642044e988ab1152534c78b8eb709f613bc947914d227645ec48a979524fa5e14aff907ea10310f421c89cb24b32754a55c8270efe4742a8dd51b1395582e465960aa3db47b480694ab216d546e4e0951b0872274c45588a91d86209ca69905111ea287c21d89b922e226ec4de81ef2e3e26c42418f171d6e3d8c7da914d2f2a49a4a2495ab2702482cae892c72a3256b48de925924d64204bbe8f3326ca42a404d89bf2826247447794e925da53c4361850b0d823d54a4e55698fae4942a8dc77f2a36534c4e089bb1d8626e48b889bd03de5c7c4d88483229a5e54ab489d52b5a56aca24822b269156b6413957b258d4d26a8d89d5137e245ca6989c113763b0c4dc9171137a07bcb8f89b109063c5c8a6979525b63d8cab488ab1152209ca2496072d6e3d2c30085fb26922724ad6858923e21cc496855ad93aa50c4ab88f331ef23d5ca8f91f120121bfcad69466a6933b0c78b94d3137245c44dd89c1137a07bcb8f89b109062754a8d88a9229a5e5496d8f63137e245ca2496071e96306445596b72b3e55a459e882700e24d24935944d2896504c1b991012a5e52744a8913724a22224bc2534993722704a698ec326922f8c45588a922e226ec4de81ef2e3e26c424191db022e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5324a6992e32c9a26c460c931f2a3a38dca8b52df9382480421e89d313762874a699735229a4b04aaf94231eba26f49769625137e26cc4dc944925be120c4d8811527d54b7eaaf94d31382480421e89d313765cd48a692c128463d744de92ed254e272c4d98a4725be2724398965725a14b7e4dc89bb2e6a270490089cb1eba26f4a69843d0876557c4e98a1d16d2453496096db1366508c78b8eb7251e4bb452393fb25be5124b038ce5190a31b48669625195e471c9db92bb1f3a2cf496190c121924c545e98bf3137e56e4605958527de431c98b8bef2fde556486f94e718fa4734b6393df2f225f1463c91cb278e40bc8538d2f2992301c7238e1725c601c4b2d924b012a26c482a86e3138e34dcb378d431a52435c69f8d5b207a38dcae097cb1a763494a29903127c64fa463a8e7b1832436281ec9bb076e40f493552dfa3b6042c08a964913621b8c89752ed936626e478b87a50f4e4a3c4e4932d1d6d3d764e09201087a274c4dd8a1d29a65cd48a692c1139626ccaaf89b91e2e3d74ad5818504a64bb4b1292a71ea626fc985818d25be484cadf815d01660e9c1c59179012a26c4241964d1d6e592cbb352ed9eba557c4e09201087a534c4e989bb16d25cd48a692c128462cf44d989b91e2e4694b2187a50f4e4a1c04d89c913624cb475b928f25da1f7464389c1087a26ec50e94d3258256ac9fa8d37138e26e40c28be304a6060c0c48e471baa385c4e5843b19ca4b8c9c2934f1c6e45d42ce95c1234e0634bbf5617903e585a7aed55f1382480421e94d313a626ec50e9735229a4b04a1189cb136626e478b94492c0e08ac9fc89bf254e4694b2191090f4a1e9c943809b01923d744e4932d1d6e5adca9590091eb23d5c275949d285e51342f297b8a85f26ec4dc932d29a63c5c8ed942f1e725ee64e5856d0fba5ee2900c9b32e6a557c86989caae6b26ec4e089b703f626e40c2810b16d2557ca698f172e6a48044e996692846453493493ab137a489cb1289bf2c1e4fb44d893eb80d2025484982051db94fb64d991a11d6e4a3c36e877127f5583e672973516d24804a69955f1e2e26e44dd89c1136e06140fd89d32cd2508c8a69269275626f49139625195e32146368be5167a26cc96190c121924c548688bf1137e56e4605958527de431c8678bed2fde5f1463c91cb278e40bc853955921be539c63e91cd27924f7cbc890cd238e4edc117822d13963d4cb03960d1baa10ec723810b25c627246b180712496596c04a89b123423adc94787712c1e4fec4e38d370dc65c9c1ae966f299a520c6968045009a350cb4890d71a52356469f93ed1aaa4fac77997e72a2e38dc1db88cf24d6504cb8b5227936626dc08591a50f4a4a1c94789b123423ada9d5c9d3137626dc0fd955f29a64eac9fc9227139159a65b492012e6a26ccaaf94d3229a59a49d489bcacd327044dd89b9136e49a44e981fb030a042caaf94d327f24a9c4db94930f4e590c884916713920324a4396692895480659e89b3137627044db81fb137206140858be519ca557c63690cd29a64b8c21e843913a238d44e58e171baa1dfc900972f2c1a524ca9289c71a6e26f46439167103642ccb939593008e3e745f8914d2ab249a498e822b03be4a5c4df8cad164a101496a96bd299e471c72490292fd24c5460593b723122f4c86f965d17da539c8208c0718fa431c86e91cd262e5f14b6394d518f24f7c86d91cb2f2239ec9e394cd18ea40bc9f490a71a5e30647d7573593762704a69914d25815dfe4dd89b913925ab46b1955f29a6508cb0689d318da43344df8cad2c4a5af48e38c19234a1e948849315276e568c8a290d12fea4fbc5f890c72ab2433cbbf93c1181a539c9df8c7d2f8a473463c93c923964f7c9e39791205e5334853973521b239ec63a93e927c640c4a298e852bfa5e3ab9acc0723822ffc5fe9735262d3b0e82093ef2d362d3cacf913b0cde3ed4a465113ac3a5542925d24b21254eae4dc8071137626dc0c2810b2756444c1d983892406521a889c9b9222649aa8b9cc0723822ffc98b867522e55b4e6a196d31a6d557eaaf85671365557e4d9856f2abd546e75b86592869557e4d989b92abe56e48b8951b13a2270450e971f136210ec4ea960d1c2e38dc21e8e4729a64b8c4e595c113a6375476192e12b563064bca91db0b6a17147f0926b208a4e8c5e58be325a226f464287310e664b0c4e48d3700e251cc108944caf2b3b0ca8d89d11382272c97085fb0c0256ac4dc917113762874b8f89b10906557c21e89d308762754a698f17229a291cbca9449045626f499489c90f4e1cc4ab892d12502219c79f92aea6533b0c4e0955f25c256ac4dc89bb2a36274450e914d289208ac4de960729a610f44e997950ac6291c4e5860122e25c7c4d88483265210ec4ea8f1700e2596c96d8ecf09ee13bcb358f350e6622243eb89c7291e578c17f96be9e6b272c96887e327ee3a7489d8f352d894b86aaf89b922e226eca8d89d113822874b8f89b1087a274c21d89d513963b0ca69914d2f2a4b848ed85891fc25934822934f122644144de52e19382534ca8d89d1087a274c4dd914d2f2a15b42b189b922e22874b8f89b11d86120c21d89d513963c5c97097b10e6255c4223844b2f714b864e094d32a36274421e89d313764534bca85631d864b844e389b922e2) (q (ReplayFast.packedGroup 6 0x49ac103914d20d55b6e4e089bb03fa26cc4dc89b72f82274c8b89019234a1eac3d389c9265a5b6c4d88095248e085484956db93665cd44dd96db229a477aa0fc9b7137626cc4e991db1396507c4288849139226e4996964aa83f27044dd81fd1366476c4e589b713a65cd44dc920b02ce04548b38827136240ecb25941f287e5a648a6906aa83f26ec8ed89b9022e041c4db81fd022a26c490591672076592c814900b1056271c41397c113a65cd48b89019071606f4b6d91a50f56507ca05921f24c55f064d997c113765cd48a6856f2eee26e282ec9c90e624172b8cd6272e315f064dd97c1208626f40f789b30ade2702821d04313653f864e38d372cde53dca7d50438ade410a86ac6ff25015e0608a9780a6134c244e85043af82272c4df89bb2e6a27040fe92a513a226cc3bf906d13aa08c482195ab229a4bba821d7c1137627044df89cb03fa27444d9877f2e6a4a9483689d5046251fc8329043229a4bba832c9b3136e415c04a89b10906574432f8eb6a0875f044e08257139626ec4d989d3254a410c4df89b703fa27443bf906d13aa08c4a3f9065115245c4b9a89b924165f64a2889c9265a5a8c9c3865f21aa5d1c1099652a1ab449c90e92c6a37b4e9c963538f93921cc49c757c1af8226ccb9a9426a923459c4139490aadb59fcab657c1936615bc4df97c1137a5cd48a696c8abcf579c4e85617936e50ccb0b9648af8356ac4db89cb13765f0482b8095136226cc2418eb7237a2744413877f21aa57428dec9b30ade26ec4e989cb2b565f0404a89b1136646f48bad175136d46f64db89bf137626cc4e99057012a26c42418eb709f613bc8bd89cb27ea271c8de955f254e45348b889b72e6a477c83589d52a8e56b47f09787a55659e2aafc9b71366120caaf9786a37b27044e989bb1366415c4db80951362120c75b84fb09de45ec4e589bf2e6a50ccb25955f254e4ef4b4c91bcaabf2704b9a963f237b453483557c1936626dcbe089d11396209cad589bb13a61dfc8de89b8af8326cc2b797c0af0f26dc2c4967f2f0d5f06b9a97c1229a41aab6dc9b713a65b6c8bad5cd22ea557ab6dc9d5136e5b6cb2757c19376274c4df89cb136e5f048bc89c10462551c8318e3713aa5834849820317fa09441028c8519ca4b0c95d8be31c8e5cd48738c6d1d4e120c24689b11a6e545c59e8dd50ace32bc7ce8c0b2ab231f48e693c9268626fcac294f527de432c5e98bed180e437463c91cb278e5a946978d43219a471c9db94cd16d23b74a8e8069182d3a9e4dd89bf2f8246ec8b889c113a60944960823113aa424c1029547136e56ac4e5973513724424b6d90e11d4e59344d880690a963b72b4cc2312a8e58fcb4c89d4af835cd4be0914d20d55f06b9a89c1137e08c44dd89cb136e551cad582512582476cbe08483136204544dc5063a0c62752be0c9d5136e592c87087dd259d418e83197c0a1c327544e9964b2bf2215c7a9963f25564ef2b7ac9d1102e5bd285fd0e3217e37649e294f99d5653e487057a793923584acb97a6a0c727544de88cf1156418c8958f08a977352cb5454ffa9fe52ea86fd74d1db94ef68b89167120a50fabd3d0711aa242e475597a729a1416682c93bca9a353449de50bfa0b242fa9afd4d1217d4386870935eaab3556486f5049a0924f0298bd559278143468688bf2a19f43445f84f9d9f3a2fc2863d0c7219d4ec69d89316a1cb4394af550e3a1c63bca81ad0352f2140ce81990a6a1bf437ca7353c1a782539a86ed0dd2f894efe9df97c4a197432c98a56c786ea26e2b92c5972e4956b6ad689b6af0f5e1c4db51e18ee24782be9c8792fa5546ea8d89b2adb75b6c4ea574dae9a26c29b8d371136d4dbe9b789caacab59544e5502ba9a640aa774cee913a14e469c889baa19343244e54e899d1226dabf7d339137557d6afa89d0af675ecc4e84f5f8ac626ca7a9cf5313a55096a1289d0ae975d2c4dd5447a88e270299bd33713695f8e11c97e2a9df53bc4e84fc99f923d7aa5bc439296d5b2eb6589c0afb35edcbec51a1890646828fcc04723f14bb6a6993f49d6f3adc4d955a38636568a75ecebd137d5296a5289d2acf359e44e8571ba9a65c6ab7dd6fb1369568627495a0aedf43d4bb750c99036213c9be57af93a61eccbd75251924e4942b9ad73513653d766978faeae6b15bcb9a52018f464a3aaddc9b70ef61dc44e3928f06ba56ec75b5605938e34dcb379604a7b331d45f693d8aabf410cbc7c8492cfd3a2640f859328655666a939598aa435484744978eae6b5cd44d957c18efe5f02b9ac56713825cd44ea89cb0876557c4dc89b321a626dc0c289bb2abe2704b9a89d51396534c8328a1f229a5122b9ad73516d233944e0955f18da43344dd89b929a64b8c4d98b3d240210ec21e89cb1c2e37544e98e472c1a453496094231eba26f464292bb25865b6c7ce90c121924c545e98bf32ab24bb4b1289bf195e5614adc91c727de302c9db90c721be4c5ca738bef18fa5fbc8e697c52d8e31e49ef91cb2f224f1c81790a71a5e532496f95ab030a4fd45f18d371a864c7cb25932d1392576471b8c192a3a570298fcc6d13763e7486090c9262a2f4c5f989b9137e56e4605958527de431c98b8bef2fde556486f94e718fa4734b6393df2f2232bcbe28c7923964f1c81790a71a5e350c86691c7276e) (ReplayFast.packedGroup 6 0x3adc038942d0ade270496085630ada5744744920b258e4df47c493651e66525439589d9042e26fc29c971303fa07bca3f906513795c4eb9a89bb2aaa49aca09949ca18b56940aa57c193961cc4960937caaef44dcabb579ba34a0c7c93b568dad1a26ecb9a963b13715a362b789b2a3730c5c8dc50ab937626e408590ab2d1940b6816979aa9af26cc2b7914d1376535cb9a97771371535e4d9856f229a27044dd92c11366535c4e889d3136e272c41395e711561dfc4dc89bb13825cd4be091a50f3a1e9cb2191091392032499687dd218a4e14947971328795f06a6b89d113a626dc4e588272bce22ac45489bb13825f04b9a9519287a4bbc0f79607137a5b6c67289c12e6a26eca8c92ef29ae27443bf89b71396209ca1e81ef137a41bc4ea8231195a32146368be325763e74be089d32bce22a4b7a94cf1816556463e91cd27924d0c86691c7276e2cf496190c1115651fc46a959f27de432c5e98bed180e437463c91cb278e5a9469794c91c8e38d487392e5217a26e434b8c1916d257a482b809520ca26c42b685fb09063adcbe38e171d9557a64e089bb2e6a5464a1e81ef190a31b4be094d713a2274c4db89cb104e579c454877f137a5bd4a678be325762cf496190c1115651fc46a959f27de432c5e98bed180e30647db8c7527d21a5c5b4900f14a63394977906f13aa08c46568f9d1816437463c91cb278e5a947238e3521ce4b9485e960722e226e4af48231137a581c4db856d0ac6385c85b8e0f1c1a5654437886d0c2a1664b808f912f0213dc7b791d913b157a66568c8518da533ca6a925527ca4f6c9f190af205a5e6c6958d41137a4aec7ce8c0b2ab231f48e693c9268634bc6a290cd238e4edca6495e8af0326dc4dd9649090614544d8978128f15466a6b89d113a626dc4e588272bce22a48b8877f28fe26e44dd89c12f825cd4ad595d9270a482ca8c92c72b6e272439596a300e24cb49b294332b5a5df44ea891d2fe21a5caa489bd03de08e48355549936e26ec32d865320ca514476e8563042a552495c56dbafe2430cb6d55e9abd2493c18d8dd52ed23ebaaf4c9c91ac24f0ca9397072db744bc7c854d7a9ae5b6a892d679287e44944e356db93762704b6d914d258145d6a7a90c1169e2d3405b9460adb726cc4dd96db137a07ccb9a9427229a56ac4db89c113724fd44e389cb13765b6c4de81f32e6a41acb6496cd13aa45d4af4971f24d626c40eb96791f524b1c42b964cabd3274cbe096db137a26e44e095ab139626dc9fa89bb03e65cd483596c92d9a27548ba95e90d2e2da46728c8718da433465691c7276e58349fc9607183234dc5f18e4721ce45c480c83890716508c8d287a70f4a590c94389c91ac64514bfa905713624cb4a7a8eb7167a3a247d996b71d865ad4b5c90cf17a645ec807904918162fb4b4d84eb238231f49df959b1f6e473463c8c752792472c9f49343278e4f8ca6696a5215e34bc69590bb1a8634fc69d90d71ab6355ca7d951120e23aac85c93131bb65344a8b8f4b1c6d45d6b6d89bd13a64fe4b0389bb03e626dcbe0973523b6482c08a881f1362120ca1a9175222247ecbf18f8f23e21eec3e387bf260e15b4b925175a03206f4b2155e9937627040f997c113a65cd483593f9223e49e48dd926b2212026caf456db936e5b6c8ba85fd139545d6b9a89bb2db656ac8a69756adb75b6c2b789b2adb75cd44dd96db229a5d5ab6dc9bb138207f44db89d32e6a5b6c87a92112582272407880ef136626e40c18071265a272ca36884922ea20ac8b388272c9626c44e391db012a09cca4a90932f1242449788ea324820b547749640adb726cc4db89c113724fd469b89cb2db6507c65689bb03fa33945f192bb1f3a5f044e98c6d219a5cd496195af2b9649ac8dd89b128263a6c82b809b09063a2459e8eb7218213ec277917b18324c5c63e93dd276e546caaf858924f2565434b8b691f662f4c5f68c0d277e31e49e993c926865334ab68fcf299e301c7db8c752c4a4534835562593a626dc75b84fb09de45ecb1284f327ea271c4e58cad2c0e076464291cb278e5a949f493e3215e55ec811900705fe52449cb929d2b6e50dc39593652572476629b949caaf726dc75b93f5138e385c4e58e4713a6439c94788ab1c6e59e4893926f0b724e5c94e957b0e621f5c7fe92e51ac637246ea8d4d23b155b6ab689b6aa373394a0f8cad18da43345f189b725763e74be089bb138207f44dc89cb2db64fd4ad795cb1362120c4e991bb20ae3adc27d84ef22f6306498b8c7d27ba4edcb1292c3167a4304744809b24d63a6c69b8e171c8e5cd48739433270250d4b258ec92a36459c9de88151c6e1984bf895952eda533c64286972332375460591cd16d2432c80790c7229a4efc9e48bef2382535483590e118f24d0c7db925508565abc8e594cd18ea4f9c97293c7217a5a947ae90b6ab5f5f044e989bb20321e743d387a513924a3c99695af20ae3adaad7d14d2c855b6e4d991db137627040fe89b72f82274cb9a89b92416041c08b811522ce272c4d88fa90906592c764902920165b6c888943f07262754ad787d7269d5b6e80c81bd229a590aa0fc9bb138207f4b9a89b3284e26ec4e081fd13665f044e9941f2db643d490889c9137201c44e5949522ea08449a389b0adb7507c4dd89c103fa5f04b9a89cb2db6))) (q (ReplayFast.packedGroup 6 0x42faadbc56f136547666b09002af0354e44df5701ab4e5ac2765c483009626c2afdd5fb2f6144861ba9120abd3161c9a956f5aa4e4c429d9d0b92bca402c85b958120b253dc9d98ddaa8bb26fc1cf926328b95dae4ea86070c1247c4bb5506fa6721814b6dd4b90c915aee80796baaa3345c48ae942aa0cb1a34a605393936201a49c95713a2ba51c2b0ecb3d13664fa49f38c8724aa4b0ca7694d4aa035c1ca939501231145d659e89b329ea45d486097d72c394ece98994fb1d5540e681c93b2a417301c8078beea347025c8d157c7a346498a94ac9bf03364a52842d1db021650aab11d391234a0c7cb114eb18a02402275aceb51d624212a62d5972005422e893860f0c0a422ca625413833e08a2a2ec9bf073a517488a9412aaff4fa49f38c8724aa4aecabf50ad9f3a4c5c63e91cd27924d0c86693d1276e302c9df8c7923964f1cb528d2f299253d494f90cb17a62fb46038fb718ea4fa49f190af1a563a146a2919b2a4e4f6cb1590aca42f412463e91cd2792433c60593bf18f2472c9e39035219a471c9e596a51a5e53248638bed180e3edc63a93e927c642bc6958e851a8a466cb8393db2ea6485ab61c60d2d8546ce42f91b2a60f5aa4a8b4f059e0a520ab71c56f13653efe4dc80712de25144bf6545b8c0e162c9735379937201c4b7893789d4318249145379a36e5fb2a28c1090236402a8a8c5b728e952b6a5689b8a453476c08592e6aa732754306860f2a7143f63999564a40726e4a25837124055bbe893839725ea5bbc89a561ba01e586aa2cc9c908ba11e4a2c5201a2ce58849be5565936e20ac246936eaf9326dc08697c8afdb5fb44dc504da09a5592935c72f26095fb6038944d2fda512ab08d61113a1504e50b94a6af1747c4bc551a1a34226c28ddd167261144d689a89bc9e0b3c1483c503b936e168c23d9648a1570e5490e5415938e20ac0388069139250544d85389a5d626fa8b2d39113a222b44dc9165271226dc4d990d313954e264e09777271145962b789b2aa7b2704456943d25de44fc50d89bf2a7a26f29a0c9d10c124d048b25389a72222b40c2943d25de07d489f89b3137a26fcaed953ca9831814a38538da34a1034a37534191aa55963049008a0fb26dc83e956c9e0b04cc782571faf1a40dc85e508faa3a545aa2cd25728b150563979414a8bb26fc1ce839f222a51728d6c9cb135646b2ba1c4832e86423ab9ace7922a95a3624189b100d25d340715095a6864252873d0b7217a4b92a8bd51721cd5706ae090e6a5cb4b9487354bda97a439a856d3e5276242b2b09c9cb201a47c4b0950c5a18a26fa9ffd68527fe461a9c8d391137142ee69b8d3f2ba2401c965961f2b3642ec69e8d57217d4b8e80794092081439e87394d325c552ce6059558af832f4c8685391a72226ecbe094b32d1a5cd4bdb837506e20db44e889cb139226bc4ce89a314ba27044ea968503fa5c7c4d889b32aca4cec9a0900b07264e34a1f556593a25db41ca938da2ce59e49c694ff2ac94e464dd97c12d1a0e144e889a913955f06b4689d31346272ab42c31707b6461aa59d68d296627544ce89caa96752cc4dd96852d1a5cd44e589a9135e268c4e889c1232a50e48dc81fd063a0f64be0967907260e5480393910122066480594c113715f06a59968d1396268c4d789c12e6a26ec7f889c9135227440fe8a5d2f8226dc4e3882b271250544d8971f13715f06be089cb296626ecb469735135226bc4e881ff21565d5abe0c9cb2d1a26bc4e08185137152ce4dd96852d1a0e144e889a9139542fea7d90bea9af14d4ab55685ad1a274c4d189caa47348e44e55637891a20aca19568d93765a344e897352c6e5a144d95637937258dc8a689bb29ae5a344e883852e6a56aca5989c9136615bc2b3856d0ac627040fe92c12aaa412cbe0971f20d6272c9fa9167103e4444a4889b1224a271cbb6903b060246ec82b8091200e408c18b941324d605a40b3841d1dfa50b2a09c9c92826075c93789bd2e763adc9009280a37746ec87e816725bb47fc76e8317063a4b72a59d5ab137245344dd94d72d1a27441c29735063e0dd4038841d223226cc2b7856713825beca1681fd2582026c0488efd2966401c892976d2452459c3eb937cac6f26dc4dc89bb2e6a58dcb1d5685a29a15bcbab55d19daa5abcb02539b8a5e14e49ba568dad1a26dc4e588271376535cb9a914d13661dfc2b7856727362704ae889b1012a5a144e487312f824b0496895ab284e5d5c8a892c5137207bca3f816302ca4a1c4de9127119e514476e9379063a0fec77289d51d420df4b53945aaba326cc2b789c12d1a26dc4e588270efe26eca6b939b0ac615b42b3914d2e6a120c4dc92c12ba2272439897d92f824b44a1392ef2eae07bcb03947f137a23547f48fbf2dc6465498390571d6e13bcbe393ad0b26482a983c9bd136e17ec4e489b9090626ec8ff904f02da5144a0993070b6a164ca3c937109ee13bc9d6938ea60f26f44db85fb1392120ca1897c70b4654342689307275a4172b71c9c9136e5b8c3d3920ba6e23ff49404fbfa8fe3fa44db8483234a3b949408fbf1ffa4c1c9b88eb70b265f1aae8c9b31372159c8a689bb29ae5cd4b7d95d12b564e7c0da9426aba3535c18f97352d1a26dc4e5882713661dfc4dd939b13720dd420e9119229a159cb7d90570906) (q (ReplayFast.packedGroup 6 0x804a9d824d049e31ac4db8be31a6e26cc59e8c7d2576433c96193ef239a403c60593d9279244e49df93e3268631e485794cd239640b49e396a52da634ac86b8d3f1ab6443472397cb2a2d44364dc933f00d24e4434e967d137e550c88693692896481c1049115062e3b741a89503005200ac17f97dca21b26e499f806927221a74b3e89bf06da103c8ff942d012e44349319451005200ac9b351fba29a59f44df96e3138208c44ea960d1baa47ec6728c19137256e482494c3195e08ac64291c7276e272c4c989bd2b6638dc4e8933f27221a745b4958529ea3ecc52791e120ae02544d98b3d18d64b0c9f78c7d218e473486893c918164d0c9df8c7923964f1cb5296d31a5e53247a58d37211e5f24ad58185136e2f8c95d95e92a3a448476157c99a6e33944e0822b190a30644dc95b9209202546358c7d239a4f249a18b692b0a53d47d989bd13664b0c59e93ef218e434460593bf18f2472c9e396a52da6530c8e393b71a5e532486b808f012e08c44ea960d1baa01a471b89d12f9247cc88692bb1c8e50b4807951717de301c7db8c7527d24f8c8578d2b2c0a59048038d611de252ea847cce5195e27044df822b190a56e48248c7d239a4f249a194c3238e4edcac294f51f664fbc86390d118164efc63c91cb278e5a9469794c92da626f41188e3713a204340b489b717c647cc95d8e47211d3d2eb7189c12cfa26fc11589bd267e4e444d9823113aa26e40348a4f0ef63d2c21e82532f925a54415848d23b60434ba3954128614786b3e89bf2dc6270411889d52c1a37548fd8ce5183226e4adc9049298632bc1158c85238e4edc4e589bd2b664cfc0348e3713a24e4434e8b692b0a53d47d991ff1dba103c1048e471366545c96191e12f924b14a2692bb18d60434be08bd318fa2f8c6058bed239a4efc60393c918f23edc9a191cb18ea4f1c9f496a527c65b4c69790af299234ac8cd9139201e2cf49f751e1adc62704b3e89bf045626f499f93910d3a47fc207823113aa264c4d995db149e43d4a1189b92c863d4cb22960d19ca3064adc9049298632bc64291c7276e08b4117960716d25614a7a8fb32b5606240c2825302d23a2494989b717c63d2cbc492bb219e34dc5e98c0b29962fb49df8c0718fe3edc8e68c7b2792472c9a193c72d4a34a469f9123215e4f8c9f48c7518ee31ac92a86230c5e5354b25900f265a478494f89c92f4a404c22a97b0a3f726ccb718ce52cfa32bc4e089bf0456321460c89b92b724cfc9c8869d16d25614a7a8fb300d2416c5f190cf18164efc4de89b725762f4c5f68c071f6e31ec8e593c72d4a38dcad989cb046227548a691fb18d631d49f493e3215e34acb068dd5209231fc8e693c92686530c8e393b71a5e5324b6989d12bb64b0c7c38e472a2e466c89c900f167a4fba8fdc9b900d2025408a8edd041252527c3d33f27225b8c4e0967d137e08ac4de89b900d2416c4db823113aa264cb038a4f12b610f48f995ab2e123f347e985872bd243e4974915d22215c269a797b12e124cf2ad9c9cb2dc627044e889c72a764cfc9c88a4f2cfa26fc4dc95b323b6045408689b7105645347a58f1713661decaa9848d2b5651eca189449045626f432892daab67271c4dc933f00d256cc8a689c70e66268cb7189c113a254ec99f939113723d2c21d89d52d2a56ac0c289b710564504997955313655a5639989a3267e4e44527967d137e26e4b7189c1289a4e8ca2495c7041208ac4d991090ef63d4c95387e312da25c4a4f92d12d2a459c7c34f4b93464cfc9c8967d137e26e4b7189c1287a50ecb6495ab030a08c44de89b713aa20ac9fa91b32c6156ceb7189c113a254ec4a5895b087a26cc39989b92dc627048a694272b66061441589b6aaff120cb24522b93a2233c91553d9a18e4f64abf523fabaa4fba99fc9b50ace26ca83ec9b11d1326dc2418e8920f953464e594d1267e3f4c424923ea9a326dc241933f20f95bd64e48d612de95ae64e483752b153b0e7239516acfb1a5c34a967ca70f26dc4159386ae8353ec87194f92e8149b693691aaad6f1a3c346967ca0333f24b1a564da80e459c2e69482a27b44f44de524f919a1d9ca3f52f991661dbc97c5549ab6e2702ba2c9d322ba5d12af7d5ef13a948ae91589d09fef32b44df94cf209231f48e693c9268643348e393b71a5e53244db8be52b262fb48078ff6aeab31b48ae8c6aa11b4234a3d5747ae8e4b6c78b89b4abab2d3caea8b4cae534f1c9e78cad27d256e4b9451239a5a34946a19122afb7350469f97db1a495fae4e587312fd548fe90e929caabb0db4aae923ea27326fc65795b922714f869ed93e12ea95f5624697d4aac35584a2b567da72226d295fd2bf13715a564e59695103a527a9c3c48d270d5d4eba9967d137a564c4db55ada7c64f6c857978cada734bcb69540da1ea2144a06535d9376163c9ae556d936e161c2c7956ca71b45c49c6554b93a21dfcaa555bd9376274cb71953caa1b272c10089b7272a43d439889bf0c0a234c4e5820111f623f44db89b3293e4df49ca858d2c6a3ffc7c188592a1a18041fd89b1293a13dc279806913b214e4a1653558c5a23cca3e957d26aa527a84ad3b7212942ee7ce931718fa47349e49343219a471c9db8c0b277e31e48e593c72d4a34bca648d2b1a8a435c9c8858d0b1e42ecade56a39baa) (ReplayFast.packedGroup 6 0x5a06426900cac2f26cc8fd89b1267e4e444db858d2dc6270452789d113965d947698f171346120cb2496172b9a5a04a3d914d2581585e99f9391149e5b8cb3e89b923f626c44e58fe113aa26dc2c6848313822744bb28ed31e2e268c34e89bf2846585c9ad947b1dda45349764eed8f4a120c9478eb6a6b725043d289cb23f626c499f9391136e163424196492dc659f44dc8a4f1fc22754b40860922764d6ab0bd33f2722293cb71967d137247ec4d889cb1fc227544d189b72c2e27242c684832c9227044e897651da63c5c34e8f53254e5964776947b1eee5a04b9e967f0c9644bc30486531112515437197029ddb272c39989c7137201c44d89391136e1634241964913825d944df8eed0456095412989bd2cb649d4b7595e31d9244bc87b967f2db13bb64db89b10906272c4df914d28924bb4ad58e88ac2f272c4d188510e621e9cb2c92a6a4eb26e403896ad2de249d2976c9bd031a270411589cb13624e444db858d2c923c5c4dc9449258256ac97695fb138e272403896ad2cb6585c7765681adc62704b3e89bf137a08ac4e591fb13624cfc9c889b70b1a120c52789d12eca26e47f089d5136e272c4d1933f2722293cb71914d289256acb9e8849259e1f747a9576584025d92769d6e3137226cc76996812c7626dab40d33f27225b8cb3e89b9149e47ec4d889cb1fc226cc4ea89bf2d0226f48a696c8ad03120c99f93910c5e188caed89a3149e26e4b718eb709f613bc8bd963b1ea613bc24196491d92573432c912f0cc259fc953968128053b4eb7189b913823b4c4db8185284d3b4e99f93912bb6293c8fd89b113961634a3d8ed3137a120c99f93910b1a576c4dc96e313823adc328957f030a509a769d6e32cfa26fc8a696c89fc327444df89c1046210eca239765229a50eabb2d391136e16340fe81f7137a26ccaed84832afe51ec3288eb6a3f745348fd50e9a16e42f4874976525c95f1e18f96b8a417472c9ea8c8718ea4aec9058fb6a66f4cdc18f97c6ab674574a3d51fba3f6272cad989b9267e01a471b89d127221a74b3e89bf2dc627047f094492876534c21d843d13aa391ca8b8ed325fa43cc8ff8edd015a59044e497df136543ce97e89b9267e01a49c8869d2cfa26fc04b808f136659b4bef89c8a5fb4cfcb3e89bf1372442497e96429da75b8c672967d195e30644dc89bf2b724124a61933f27221a745b4958529ea3ecc4e09449030a2f8c8678c0b277e31fc9ee93b7287610ec4ea960d1baa26dca698183031256ac7678ed32cde43cc8d289570f4e442494393f51ac631ac69b89b3167a31e4a65955127de4f4c86393d927922fb49f19343180e42bc7db952118ea5a949ea93c6a1e74cfc9c889b92dc62704a24818505fe50ec21d89d5087a534c0c181892b5601a4527869d2cfa26fc879862f012a04544d992c12c8a3b74bef9553254e029c4e4930b25ae5ab48bf95cea1e75b8c672967d195e30644dc89bf2b72412499f93910d3a2da4ac294f51f662704a24818517c6433c60593bf18fe31ac63c93d327924d0ca6193dd276e59bc69694c9287610f4a698a4f087627547a9960d1baa26dcad590f3246e4a9c426975317a642345f693e3180e42bc7db8c7527aa4f1cb5296d31a52435cb028733105652d49b750f3adc63394b3e8caf183226e44df95b920924cfc9c8869d16d25614a7a8fb3138251240c28be3219e302c9df8c7f18d631e49e993c92686530c9ee93b72cde34b4a64943b087a534c527843b13aa3d4cb068dd51e2e56ac03489b32fbe2724879884d2ea62f4c5f68c071f6e31d49ea93c72d4a5b4c69490d7211a4f8c85790fd2c094236a7a8fb317a62fb46038fb718ea5872879cf5305fe26dcad592a72cb25ac495b929d21e659fc76585872e7a51eab58c9b72b5626fc4dc8881265e50cca3d8ecb2f86419c0ae816106a20d5cb5857df93725b8c4e08185136e4cfc9c88a4f24221cc49539659acb24b427f0d1fb139656cc4dc933f00d227449c88a4f0d3a59f44df96e3138207f40fb82012a76287498189bd136e4bbc4d995ab2bb657a47f0894b2a865dc417f97df063e10344e497b12fd646ee8dd89d4afbf59f44df933f27221a744dc80692ee2256c4a596e313824bbc0c181892b56293cbef942d0162423485589c8a11b26fc1ba92d7222a5f0c84650ab8e625ec4bf592d113aa207c8555771aee2025ca819263062e50b27f0d6e319ca59f465789d1138207dc6428c19137226fcadc904903fa31ac63e91cd27924d0c99f93910d3a2da4ac294f51f6608045f190cf18164efc63c91cb278e5a94b69953b1a6e26dc4de89b325862cf49f793d927c642bc6958d3f1ab64aec8079139205a355c87294c3238e4edca6690d7149e576caf491fb143a4bbcad59303139601a471b8e471fc237544d190e71da2025c8ff96432c82272490887312fd64a9c9688ffb2cfd439e9c895e918d6385c5b489bf2b0a53d47d98caf273a498c9758edd285a51ec04795032c82163c77789c91ac256546e397b1242e439a7f0cd371c2e272cad98e371d9e3b54b378fe129ee53e487193c51baa42fc6ec95172d5e4c4cba08dd7217a43a49728e4b297e5d828fdd5b31c6e274499f93910d3a2da4b3e89bf2b0a53d47d98c19137256e482494c3195e5b8c67289c1046208ac4ea89bd190a471c9db91fb03fa)))) (q (q (ReplayFast.packedGroup 6 0x58f64c989a52c7958a6b1489c8ac6353bc966553da2ca07f44d99633229a54f2b19c9bb26b658ccbf6942aaa7b45940fe89bb03ee26f44d996770c0a26fc89f8201136e209c1df83b107924d6c87889b12b6254ec4e391db0b1e26e498197f9243a54f487a88512c622724813806d2e0154f6bfc8827133e4a72b3bc9bb26b6456cb3b97edabb626d28b2c9b3229a4594bf689b7142607ec4da89bb09b227442b2953cad032124b4057ed93a2267c41395e6a2cb45348b2535ba29a4d6c4e5899f2fda445c7818eff204e48dc8b4967d137e4cfc9c896e3138244fc52789b92bea4c0c8b2953d2a6207dc1e483cb076254ecad589b7137a271c4d988272bd25344b1889b1270a4b1c8de9621265e48748fc96e528a957d69ad89cb133e5b8c672967d195e30644dc89bf2b724124a6197ed18d631f49ee93b7222e3c0c7808eff22d24cfc9c8869d16d25614a7a8fb3149e27041e395f5136e2f940fa95f7219e26f464289b3167a2f4c60591cd2a8a4b0c5f693bf2792271c69b93ef180e31e49a19581299a403c7db91cb1a5a44e463a93c71a8653dc9f496a521ae4f8c69490af1a7e40b46ad8d5721ca53ec87194f9278a385c71a8dd52e5e4ea485f8dd91c8e2754af290e8abeb4d6c8b489cb133e4cfc9c88a4f104e0f1c910877f13655fb6bf689caa22f445c4e596e3138245a4afa953b138e28749ad83bf246e4bac99f9391149e26e4bb289b1292a550c13c811b22da05848a695bcabeb45344e5933f136645a49c88a4f2dc62704afa89bd03ea434c4db55f5a67e4e44527923725d626cc8b291692dc6270412c967d137e4d6cafa8827136e4de46b096e319ca59f46578c19137226fcadc904918d631f44e0916926b64cfc9c88a4f136657d441389b703ea32148e693c926861a745b4958529ea3ecc59e92c327de431c8688c0b277e31e48e593c72d4a5b4c5f28bed180e3edc63a93e927c642bc69597db1ab65444a6995451a6e530c9ee93b7299a435c12c810f2746272470b9611138e38d481292371baa1dfcb9793a90f4e1cc472389d525ca4a9cbc290bd25164624ba993531ee6403c9c59013227226c4acd902d00d2011c13c8d571d8a4c6485f80972d5e5d02945cd61139226e4087902518323f4c800959525164a0485b944b1362485c78580471b8e4e4c98c80972d4d48de99f93912bb626ca88bc9cb2fdb45a4b7189c1136607ec4db81fd267e4e4452790d2a09b07d44de904d13654baeb3e89bf137244548b4933f2722293cb7189c1292a26c4975825704b2272cbb29164a5d759f44df89b9222a4baca4a89b126b626848b4933f27225b8c4e0913f149e52b4bf69117139243d43d392372f86529ca3d80c30b2a162c97783c7081226cc953954b201a272c8008731251548de8b4933f2722293cb3e89bf13725b8c4e09303246e0fd495352eba6b645a4b3e89bf267e4e44b7189c1227e293c4dc91db28f65f0c98183f504b209741e392eb1e3246dc4db89cb21a626ca975d33f2cfa26fc9c896e313824d6c89f92eb29525f0c91b89a1149e26e49b48fad01922724b2192a710a2272aa4ad1692cfa26fc99f93912dc627049ad913f149e26e4a4a91db28a251ecbe193031e320964938549593724cfc034935b134245a4b3e89bf27225b8c4e0913f149e5134a4a89cb2b5606240c1818504ae576412c90f5136e27248b29303270a5f4496383c907960ec4a539621138e26cc83380b1014e4a84b588e73220545a68a6967d137e4cfc9c896e313824d6c89f8a4f137245a4a2494d3139606144db88271da60f14a7f92209da726cc9ad967d137e4cfc9c896e3138244fc4e589b9289206144db88272b5645a478b94d3149e5764a49877f139210ec1d783c11222275446588cf1da64e04aa99209265a271c4d8947b23f209cc911969323ea3bac83391f725fa5bdc9c24ed393964d6c99f9391265e58d442492c6a6b726cc4e896e313823f8421e89b926b63b4c0c294269da727447f0894b128a256cb7189c1087a4cfc9c895db1da626f4b0b96072cfa26fc118935b139626dc8fd89b109061634abf8ec913aa272c75b865f284e523494d95ab0fae4d429add6e313824cfc9c889cb13a247ec4d88a4f2ec9585e4e589d12dc627048fd89b1267e4e44527976513a25b8c4e08fe1087a4534a1d4ed393a25b8c4e08fe1087a59f44df822b03ee4534a1d4fe1adc6270499f9391149e27448fd89b113965d94b3e89b91fc227544d189bf1da63c5cb0b818513664d6ca118eed229a291ca2495c704563b844e4807126f25bc47979055251e4fec46e94811d6e04ac8ea53fbadc6270499f9391149e27448fd89b12eca26e40c289b32cfa3f844ea89a32846571c4df944904563b844e49055251e01c4b788f2f26f2402430494790256475475b5055a67e59f44df89b92dc627040c29379204e274403896f11e5e4e4452791fb13625d94a248fe113aa268c34e87a520aa4fec7a989c70dc64e2c80693530216596c95f839b05fe0824a2081c32ca53b8699f9391149e268ca1187310f4e1f8c95387bf12da3b8489a4eeda67e4e4452796e32cfa26e48fd89b1139627044e897652c2e06144df89bd04564534a24535b93725b8c4e0818513964cfc9c8967d137e293c426884910a25c649d189c923b64de4813900d26a626f4115914d2891) (q (ReplayFast.packedGroup 6 0x4592bebd7d72baa26d291fd0c11f66432c91f8b68a917522c4eb5165a2ca22b44e881f7137a07f44d9963326464d6cbd7961522f64b9c28a97bca2f745ec8a697bea2f726cc2b389b4af7f45944d99323136e26e42c689b12c665efc31291db115a27440fb89bd11765854947917b2a76271c0fe88b926b6408cb03824d26e65c14a269279273e550c4e4952f0e6208c498192d0a04745944d99323136e26e42c689b12c665efc45689d103ee26f445d9615251e45ec9ad81fd26ae54ec4e391712ff226dc2c689b11372408c9ad85150ace55b4424891b24f25fac4e483752df60c7c90297092a064804a1057eb92362124811935b0e625facbd892d122ce27547ff93092a065dc476e9773137d5856bd79165136658cc99189b725b65854b3685c30b8e5faab36d35b22ca4c8c4db89b32f5e58cc96d8483136259b4b0a885125ee22b44e881fd03ee26f48a6917b2a76271c45d97ef25ce4d8c4df860b20420c0417f92630ace5dc493c97332a6540868b288ad13a207dc4de81fd26b626ccb1997ef137e4d8cb0a8851264626dc8a6917b117222ec398902112725cccbfc96871ff64b42b99c9bd26b6581cb99823126e65204a3489d4a043585439897af22ca26ccb198567115a27440fb89bd26b607f4bf789bf26c64c8c4db92db090626c4b36885125ee45348bd88bb24f25dc48109009240e02d47e18ee52859481ebd79165136658cc2b3966d115a27440fb89bd26b607f4bf789bf264626dc96d84831362585442892f7229a45ec93c97710e624d8c45d92072b623b94ba797f8a5ef01a44dc5207a6b65854428917b24f25ebc8b289b32c66159c45689d103ee26f40fe97ef137e4c8c4db966d25b6120c4d8914d26ae22e48b897712b6256acbfc89b92c0e08c490392f72d3d56c68b288bb26b626cc45689d103ee26f40fe936320424024b1997ef137e22e499196872b625ce489d915eac2b4d6c8b29323136e26ccb1988ad13a207f40fb89bd2cda5ebc96d8483136245348bd953b138e22e445d9171139201ac13996152a7a159c8ff942d012e5e84bf79363137e3efc93180b52d0e4084424900912363f1c9be92cf2375508698489d49f8f58843eb8fc728415e868b289b3264626dcbd7963325b6120c4d8966d26b622b44e881fd03ee26f4b0a914d139201aca9d89c72a7a159c8ff8097011e50b41398ecb22f618942db89b928ea51e4ba49163224e5e84b10933d233e401cb5c90f51dce5e8c93c553d890626c44e4827300d6453418082ff0ace47fca16950324c63bec4df922f28425fbc87a96212a7958568b289b3264626dcbd7963325b6120c4d888ad13a254ec4e389c904e659b4035914d1d960c542b3961505fe5904a81941d1d3e3b72b0ad165115a27440fe8c6b26462f8c4db81f7137a4aec7ce8b3d13664b0c86097af2c662724b36856716d23ecc5e98bed181a556463e90cd190a47349e8831f1c8e375496d8483136254ec4e3827300d6358cadb8ce5229a3b2c45c935b26ae565469b8e372c2a476c31285b726325f544dc8c1928ea51e4ba48e1722c6590406593bf2c0e4b948be919f169a31e497790bd1dce3bac14693ef2396060c0c490b7202a5a4480793cd21295856b36831f063645944d99323136e5ebcb1992db090626c48a6917b115a2744a9d89c703ee26f40fe88b9117645c49ad97ef25ce4d8c4df860b1f7e5a1cad8884924f24c2c48d961527393efe4e895ab0b765fe47df960706a25caca40566d9366159c4da517ba2f61eac4da517ba2ca25348d297af115a27440fb89bd03fa22ec4d99633264626dc9ad87ab0f3a1e9c94789c925b645343ee8483136201aca9e97ef26c626fc8bd91ff2042023c04b966caa7b170c2e3937ca6074d644ea557f936e1634abf57af948e26caa7ec4f709e653f297bc37513922744a9d89c703ee26f40fe96070e624b449ac8fff13aa53bc11892cd211251f2ad8d165115a27440fb89bd26b626ccb1981fd2fde26fc42488b9264626dc8b882312d322754a219359256d58cebf69391148a26d28b2d16503fa26ec4d996332fdb1364bf65633a2ca07f44dd8201136e26ccb1989b926b643c44d881f7137a56c497b953b138e51c430289bf229a5ebcaa193032e02445481396812c6a268cbdf953d136a5dc481082ff051645ec95089692c423fec968553d8ace26cabdfc0692f514c0ebd7914d22ca07f44dd8201136e26ccb1989b903ee26f49ad94710c0a26fc981860b0b1e476c87889b12b625f0cbdf953d049a2754036963d2c5247c44e4873125a15ebe8b281fd137608044db89b32c6626e40fb89bd26b651c4302930323b643c44d889a32f5e40d4a9ed44d049a5f0abd7c06900da26d4bd789c8a06b4594a9d8d3703fa31ac1008be3136e07dc4de92bb1f3a26ec4d9963318324c5c63e90cd190a47349e8935b28e2181465793c9279626e44df95b918164efc63c91cb278e40d4a6695b719ca5a94b6990d71c8e268c8a693032a7a38dcad8858f2b2a43c44d88b3d258643044e38dd50ace26d45b495851f664fbc9ec900f27c644e4857902d1a5634fc6ad8d5721ca53ecb1492ef28de082488454fb8c0a26fc0a68147049a062490a8e17014e4a4ca7b94fb217e438ca7c93c51bb243a2a45c9b1138e010ca458e7523195c061a88357222958a687a88512c51) (ReplayFast.packedGroup 6 0x4fcc4db858d1362481487a90c3269a012c4d997ed1d6e45342b3928f251222ec7f1534da72216344d8807126b626f48ed9665269a02544d9947122e222ecb3c928f224e51d42db8eb6a7e726e44e991652dc606148a6943cac7726e40c2939ea41b0c7c906568bad16272abebc7312c424e442c689b913625ae439989c6ad1758849c891db0e661cc44e389c9063e5a2aa2cc45b28b14be697c89d0a36746cc4e55065a0ca26ea99cd33913754e369ad938c9f273e4cbeb567d93a64c2c93955d193a61eaca3750a19362271c13e90a0a23b274c9ad911ca4e7274c9ad9272a8df274c9ad946ea4f3274c9ad9278a8b311fca2c5501aa022742892d5ab22495f4e42d97d2aacb55944e54ecf9d9e57429ffd3ff13a55dc6bb889b4aadb55b4b25506fad6e41ba782cf05136d4b7696e89b4ac734d6cb1c524fa49e274297cc99b25f146ce4ce91b2ad875b0c4dd55e9abd226eaa2dd45b137549ae93589caa6735adc99c5685ad0a274ab1bd637136d46e68dc89d2ac17582c4e85523aa464e429a9d353137548b629a922ca6bb4d6c9ae57f7a2e25fdaa5bd4b713a55e0e9ad9782a72b4e549c850ffa72a4e429b0d3612721456e9ad915aa6ff4d6c4b4572dab6e2702a84d0c12a115f5e7cb97d6ad1726e49cf96b913621634b45506ba0d626fc4de89cb29a65cb443d88892d3e10f421c89d113aa4aa49bf90ff10ae5df2b4fd4d3272226fc30289d326b6563c4e8843b13aa1ac4bc1891710ae3dbc88e88b92d3d5cb64dc94d320d6476c4df89bd13964e44b9689b7030a48cc4e9958f2746274421d89d5122e597c82f5233a9a610f421c89d113aa1ac483687d322595cb64dc94d320d658844de89cb272216342c7858713623f8494e953f21ea27249b0952926da0c7cb5c89c6aa534e444df860513a654a49ad8fa113a13f864dc93910b1a26c403485870b1e26f48ed89bf0c0a56ac2da944d2552274421e8fa11fc2274a954c9bd27221814ac7962f2552274a7d0d4d3137e10ec21e89d513a61ac4bc189170bce5a7a835c9bf137a272c9c88a571102225c4468899138e41ac8c58fa1136e209c40a963513a210ec21e89d31fc25fc43e7972ca3172704346918a9f433f644de93910c0a3e8450e89d12a525f1c21c8f6d2c5e27527d0d1db0b9226e40c289b32722459c78b8fd92c9a520c02389b10b165f1c4e8843b087a27544e98fe121863adc48b905f251e3e8488e57c7ab1e20444e9900d08725c2a835d14d20d656dc4e597c724653d0650992eeaf8f27048b289d323b626e4be389b714264e7c39889c8af8f295c4e39621272216344d887312f8e2722919c9b31382295c4e391672c4226fc9c892331e8259f4a1e89d3137206144db858d104e26c47749503062e1cc4b5c4f41936627044df96e1136e50f40c289b8a46726fc91996e1136e2704a1e818513715b869c897ed137a1814a3891710b72209c4e8943b222247f2919d3912cfa1a4c4e989b92df61cc44e4506bab6e272c52b89c7112e45348354fe5a7223f942dc91fd224e48cc95295b7138141ae9c889bf13962704952906b1fca5b844db85b9246649b689391fcadc35ddc4dc52338c7618bc41396352cf2457491989d29fcb3f9c7f291fc9fd3163cb1a8fe92dc159c67f59670a573272c4d992312ac949be89389bd26b6581c97a926f226213cc95c969924da3d04a3e55f7a57657dc4db579fa19e5e7cbe05353afda4d4aa94c9d32dc62704ac7d3912dc622b4ac79165229a50f4a948185137154a6a949391136e209c456958f22ca5b8cb1d899f26b624448a6854d0a924fcc4df943d287656ac81f8969122e247496389d51fd2475cb1a8648a07f4e44456958f22ca267cb1d854d2aaa4534b71943b27e626fc2a1854926b6212442692c1207e420c49f8f7aac7745344cf89b5272222b4b1d958f22ca5b8c9ad93f3137e50ecb0395df12d258fc48b93f913aa475cb3b89b720321924aed89b2acef59dc4da9391115a563cb719777137159de4da9391115a563cb719165133e58eca1d935b2bbe25a49f989bf122e27548eb96771365577e4da9391115a563cb719165133e58eca1d9607287a4fcc4df935b2bbe2144424884d2c4e26e44e489b72e9640fc18f893f1fc6547c3029672a07f581c456935b24e640fcae989d523ae54dab1dd63b136a4e44456958f22ca267c4dc914d0f4e27244da80710f3a1e948d29391115a4d6c9f9979d2c8626fc4de905729815e764da93f32dc64e449ad943b285a581c9fc82392f394fceb7193f3272158ee4dc89b5272222b4ac796e32c7626d44cf89b7104e58ccad587a7139226dc4d9932d0fba4dbab19d391115a563c8b296e3229a50f2bd4d72f13653dc6a158f7128e1563eac797a91365563e4cf935b272226e478b958f13aa58ccb03825504a644fc4df8917209a25a4aef8849109a4e8ca8f91db2eb941364ea89bf122e4d6c3d2879d22125e7697995eeab1f10ecac790d31365563e50f8439087626e478b96e32722267c9ad89b7030a26ccac793a32f3a51bc3d2914d24d251248269470ac6726e4b71899f2c6626dc0c29759229a5122b19c9b91e2e5b8c9c8899f26b64534b198a1d087a512491a95d9139226cc3bf95252c6a50ac9969380ac67209ca4989b2abab09648b2c9b322ca4e442b389b4ae5b5cb44ea51659346))) (q (ReplayFast.packedGroup 6 0x1a46729391137a274c4e88d37138e32b44df8c8506ea3584a51917107064574baa840b22a631d48ff942d27d2023c9f196af215e3754a9054a3a3ba27540c48183136233949c889d313a210f44e38cad137e3214b42926d03fa09346358c7527d24f8c8578d2b2e86528c90e83fb2a6a5a3474082ff2c6154d6a818dd51d9d3a064d880692f125a34071832b06523a02ba1c9b1009601a41c98395259a540cba19534a4db50ec9369678ab6b26744ea81890306271c9c889d313a25edc4db858d1362012cb6990d700d2161cadb8ce5087a32b464291db21ea4d848dc95b501de095c6ea8e83215e4f8c9f48c7518d65d5404a9563039e59e4bc4831d1d465aca741d6d321ae26c469b89c71a5634fc767950328365e2413b8e83200e4a4c006912313ae371c1978dc8ab6b274c4e8843d133a275487a91b9138e26c4025954300d256dc67289b3272232b46428dd523ce31ac63a93e927c642bc6958ecf2a0656d4a0d89c904ee553c813974ca3cf274c4e8843d03fa45748f3943b084259e2ba6d1b91362271c65689bf190a26f46358c7527d24f8c8578d2b1d9e540c803974d2e863b7480591531e4245c4a1c4f31a1de272c4df89bd272226e44e993f3138e2744bdb89b70b8641ac2e3939521ea50642c7858d1362550c8ed8069289a44049cf89b3087a5dec8a691d2aef72724245847d0b6e26f44df86051fd25deca3c8ffb10b2216c27984ef293a4dd49d68f37271d5edeadb914d236943be4e589a91372274c9f989c721de5edc4db95b7137a4e447989407229a46d402389b10b1616544d991db030a4e7c83589cb137e42ccb0992052a4546d60c2820123e5481646988110efe4812b09c9bd27224534adb961325de59c486a900cae1727548f8970aa16726f49c8914d137206149cf944b21ea42ccb09c43913aa4354b0950b3a1ea56dc0c29391137e26f49779671201a43564e489b31d6e568427d84ef251e4eb486a567193962044b38949eaf6f26ccbdb877f216543be4e389cb21de46d44d490b393a64fcc4df939120d642cc4ea8439137216344d880690b1e161c4e58827137a18148ed920322364df48b090f51fe651fc4889361225e48ec31688b3232e5fdc88094752aee3b9288dc9b9272216344d880690b1e4fcc4e989bf23b656ac9cf911b289a27241b89101229a16d49c8906b13a6272c413858d136201a4901887d0c0217f47c195ab137e42cc4ea8439137a1814bfc91d3287a47f480c94792d16486c7fd8ffd10b2488431586932a1a52741df8f671366461c27b96e72f35480e2c689b12282527cad590f5223542ce4e58827137a1814b17932f133216d48a051b58efe26ca877d0ef0efe26ca877c9b913a64fcc79889b7030a26f44e389cb137e43bc46789d5087246d48594f31a7225fb44d950b393a626e49f989b7030a476c9cf89c91396271c87789bd11a64d34b45939120d626fc30290b328f226cc7b689bd1372274c4db818521de234c9a691db1e624e7c96d97b729263d7c8c49167290a04ac2d7920328b2453a859c9cb135232146568c1917ca26f44e593f3138e43bc32f8bcb1f3a4c5ca6191c713a626e44db818523b64e7c4e488d3269a5a2c7248f311c6a233c97290bd13aa23546b093911a6e385c4df922122ce3f648599483299e31ac83289b3167a44a46058c7d19ca4b0c277950916d24efc8e693b717a631e49e48bed23964d0c60393c7299a3edcb528c752da64fa486b93e3215e34ac69f8d5b2a225a8c5a78b4d2b3e02bc05b901f200e5abcb378d251a76355c8389501203a3dcc2c5901313624104034900f20b653541b6837124aa5b3c9d955019c2e272caca950126a95a8e8ed89b9136e06149cf8d6118322f947ce931718fa47349e4934318164efc63c91cb278e5a94b698d371a5634fc6ad95112986471c9db94cd1392385c4e593ef201e535492a93e527b640b46ab96a31fa65c1caca9355a78642dab51c9b9136e30645f28d371f3a4c5ca6191c7276e31f48e693c92686533460593bf18f2472c9e396a52da6435c9c88e17139640349c58f731362404c034959b20b60dc488796a3216d5a2e4de88cf13aa10e4469939120d626fc302862d116222cc47888f32d16527c8da947926aa486c73c900d1dca3dbc89b94a0a36b45348e9534d9372476c87a952328955a2e4e5865b1eda5df4aa7968aa1df476c4dc89b7030a3cc44de939113a626fc87788b1269a534c21c91b5255227547b691f12f8d4d364db91db137e26e40c28f31137a43bc9a6927f135251fa93fd391116218b44e991db137226dc0c289bf0c0a459c7f394852efa503c1b8944f2fee49fc8a691d328f94d364de93910c0a51dc8a691d29e6326dc1008f30a40b26a4a3f53f3ab6e2702b45d21b293d41ae83596e3138141ae4df89bd272218144e591db20d65a2c4e996e32b1e45944e893f3234a1ccc4e389b9240a22444288849109a441c9d188951392057c0c28315136e163439587372ada26c4025934d2cca2484068950324e626cca1d82ff24de5eaa902c733138e46944e9958f13a24594b71935b137a4e44302920513aa29749c6927928de5fc4b3c8921117222ec89389b3251e5e648e1912f288e26da902c9d31326417a9f9d68b20d626fcb1089cb0e66297439889c7139226e44e991652b1e4d6c4de93910c0a) (q (ReplayFast.packedGroup 6 0x474a9a6c9d113a6272c8ed90ef269a4e7c3c2882513925a2ca3f55b5a29a272c4db96e313824594bba89b8a2df3f347e99752afb734acbed57cf936643bc24689bd25864e44bf689b90b1a272c2c3858f2b2a20ac95d93f313a6392460c906b137e181470b8cad190a2cf4adb950919ca5e7c5e993172986471c9db97cf229a45bcada953b236a47cca1d8f2b17c650dcab6818303122fb42d185a50b3e3034a6793bf180e31fc7db91cd18f64f248e59343278e5a9469794c92f6e38dc6ea899d1d6e4d14b9887d913aa4b942798b691b9208fc85e90b721625d5480789c91ac2212cb839411283231ac317921aa16341049f7901321622d3c79e91aeaf6f26a44e555b5939656dcbe789a913a145be8a695b72b5650f4a9d89a913a15f3e877848d13724e442c689b100d2272c41593f313a641ac4df89bd0c0a453490197cf2b56474ca1e8fe9243654ec316916eaf9f26e44e597cf26fa416c7f9956ca1df4fcc4dc89d320d626fc4de93910c0a43bc4e895b52f6e26dcb918f3122c64542b91d14d2e455d564dc89d318324e444df8c85137a0c7c1ba8ff12e8a45c4baa915318ea2da4b0d572393661454b918d37137e41ac4dc89d327e6271c87789d1087a56d4adb8ce5190a32b460c89bd13664b0c59e95092f3e4c5ca6191c7276e4e4430297b717c626dc95d8bd317da30349df8c7f239a4f249a194cd0b1e16344d895432d6a301c7db8c7b23964f1cb5296d300d2272c2c395951c6e39248ed956d1ff64e549b08183031244048dc831f04e63fc4b7c974524ba452c8b8975522a631d45b496fb285a4fa40478e871dfa4f8c80396a1215e0bfc6948d251a7e34ec6ad8d5721ca5b54358932f2f6252748a096b90152459c16a948aadab272c9c885871c2e275497290bd1baa42ea8dcd02913a2274c4d8954300d2339421e8e371c924e4470b89c91ac25ec4b8389d525ca46e48f390bd18d642dc63a93e927c642bc6958d3f278634ec69295812cde402ca8196d49ff74e444e59723137a26fc30289b913a64fcc4e390ef13a241ac21e95b52f6e26ccab684ef09f656dc6728cad190a30649618b3d2a125e7c98b8be3136e4aec5e98bed181a4efc63f91cd27924d0c2c7858d1362550cb5a8c071f6e31ec8e593c72d4a5b4c69b94c3238e4edca6685872b2a38dc7248e1721ea0dd489092d113923584972885b1ffe3ff442c8ffb275a5c1c85e9277216e53f45b494ed1e5607f46358c7527d24f8c8578d2b1a7e4f0c8168d3b27b634949f2958124aa4b3497194d4a9db26cc4de84f709e6527479b856d13b15c8e4df89bd272218144dc89d327e6271c87789d120d610f4ada97b7136626dc2c689b12a8601a44e5858f23b656ac2fd86011492170c9cf9395289a480c4e490f522023cc427d84f309ee13bc8a691d31fd24eb49c788591ff65c8a798d39113665fb475b4f2b8d463caaadad5b719ca32b46428c19137e26f49c889b913a64fcc4e390ef13a25edc5f18b3d13664b0ca8489b725762f4c5f6858f0b1a26c4aa196b5180e3edcada975518ea4fa48ae917122a62da41c18f311a6e5e7c98b94c3238e4edc60693bf18fe47349e49343299a31ec8e593c72d4a272c2c395952fda38dc7248e1723b6267475b89d525ca13cc27b90bd216e1f646e494ed1f9e55b4ad585fb0c024e7c9ca89c91ac20db4acb8dd525fd53b64de89b30fb23724adb8ce5195a4f8c8578d2b1a6e32144df8b3d25865424bcf93172986471c9db92bb17a62fb460693bf18fe47349e49343299a5b4c86b8d2f1baa3b3c7d792cb29d956d68a68f3113724e444df89bd0c0a274c9f989c721de2744bdb89b70b1e26ccbf695b720d6272cada85b9225e16d44ce8eb713aa1964a518c6b0c5e479c90d8fa7a1ea5062adad5b7137e4e444e993f3138e43bc4e8843d139649b40fe8c6b294626744ea54a3ab6e33946568c85183226fc4de93911372274c9f989c721de2744bdb8be3167a26cc9619509136e4aec5e98bed0b1e16344d895432d6a301c7db8c7527d24f8c8578d372f3e4c5ca6191c7276e30349df8c7f239a4f249a194cd18f6472c9e396a500d210f471b8e4913965a144ce92e5217a528c1ba8d6113964e442c3858f2b2a385c85b8d2b2da6435c2c689b1137a4aec4d992c3190a56d4b9891ff1baa3b3ca8155b5ada634dc6958d3f1ab654444e593910b0e385cadb8ce5167a0c746ea95b4a947272c9c885871c2e5a14b698d371a5634fc6ad89bd257656dc67289b325862cf44e98c851fe246546b08dd5063a5444adad0bb2e622da2798cd372b6e33946428cad183226f44df8b3d13664b0ca84979f262e530c8e393b7272226e44e993f3138e43bc4e897b717c626dc95d8bd317da30349df8c7f239a4f249a194cd0b1e16344d895432d6a301c7db8c7b23964f1cb5296d321ae01a44e585872b2a10f471b8e4920d6385c8ed85c70b6e170c23e848b1e6226744ea92e5217a42dcada9419229a528c9b091b923ce44046358c7527d24f8c8578d2b1a7e356c7d38ff1232a3584bbd8dd5234a0c74a8886af2e9a42ec8138b692fa658d27d3d3910b1e161c8ee899d0b6e16344d88069137a10f44df860522e2454c7d3902b2c0e3fa4bbd8ffb10b2216c18f949d273650b2815d43b2056440a7d3d12707523e9aa51c9d50312060cb6990d71362) (ReplayFast.packedGroup 6 0x4c02a3bd3912fda26ca8a3d14725ca48cc4de9391137e1814a3b936525ea44f49638be52f9e41bc8b895dd139222cc7f8945518d6272c4e995b5195a32144d98b3d2b6e5fb4961928f138233948da97b52a123e4ca9397ad16d25e7c60c93ef262e431c63e8bed239a30349e493bf268631e48e593c72d4a3ccc8e7920d25923b928e7cdc9190a32b4a2a8c6b219a471c67293b71a5e53249c889bf137a56d460c97cf13a641bc4e592332b2a1814459962f22e257746b089c9232e473c87a83711c2e49ac85b8dd525fd3ccebe789d32b6e27047f891b5139648cc4d989bd272226fc30292f509de51dc7998f85227a22cc964856d1ed651fc2f193b8a28f48cc4de9391137e1814a3b936525ea56d4a2a88b3228e19dc4c78fb113661eec89a5147a72226fcbf789b2ac5f26f44ea89990d62233cb17956f26ca4a6c89691330cee451c97352c7af9e41bc8b895dd139248cc4e59391137a26fc30292c713aa266435888cf2e1e5c2c89855ddabba274a963cff1137a26fcada906f139648cc96393910c0a3dfc7ff92531f925694adb943d026e513c87a91ac9fff56dc97751ad9396209c7f889bd137e56d48379233258e4e443989671235a527c9be943d1ffe172c09b900d136651347be97ed00d255c27bfc9a913953fc64e589a9272226f44df89cb246626dc5f195b52f9e41bca2a92c713a618147f88f7f0bfa5fe44e096071f92533cad292d9139235847fc900d20a644bc2ee970f1d924b9439892a51e4e4d4c4d94f278c0226f49c889bf0c0a51e47938eb91baa23546568c8518d64aec7ce8c19262e31f48e693c90bfa33949a195b511665b7c47a959f2f5a3b947b185151ed6276459f8f4d1f1e5ed47078b692a1e385c85b52a5af9e41bc4e589bd2722274c4db89bf2b6a48cca2a92c71fe25fe430285fd1382581c7e495a525b23fe4806970f13aa44bca3c8ec91e4e4b9482988d51efa32b46428c6b17c64aec7ce8c19262e31f48e693c919ca4d0c86691c72796533c60593bf18f2472c9e396a51a5e5324b6986011efe4a948b888b3232e39e4b6f91872b3e0dc499997ad084a385ca7a910f16d2371c85b8fb317a62fb46038fb718ea4fa49f190af2fb65e9c81693db27ca4954a6a900f253e404cabf89b2af4f35846ad951121ae27246ab93c32f4e549c75852a5937a56d49a989b29ff34b1c4db89d325b227247fc8fff0e624b427f8c9b7104e4ba47fc85e71ffe4b64453873113914b1e9c892c7231706148c589ab13814b1ead589b7104e4ba47fc8fff13524b1aa2ad233137a272c83797cf13a656d44df89b928aa27247f892a526e24b14ad592e91ffe26a4a9f52c5822a01a4962944b06e244029b8d5b72eed4a969c8881114c2209cad289b7258a462ead5818523153fc64d895b713723fc4ad597cf20de51544e49391246626f44e589bf0c0a2704bbb943d23a626dc0db92a51f9226ccad28483289e4dc487a873128aa26ccbbb89b709064e44bf690d49fe341bc4dc89cb2b6a56dcbbb8fa9136548ce4de89cb20de5f3cada89bf24663fc44dc939128aa27248a1955b136256ac962545593a64e4418f9744aab74e44458881b2286213c4d8955b28aa02540348115138e09f48fc941a9fe34e44458860528f65fb44d95233a72222c44e589bd20de5f3cada89bf0c0a56dc919947b2fda26ca919c9c113a626e49c8915d246605847f891951352272473f97d8a46726e4bbb89b7272222c4bab90d313655b6eb6d92e6a0df56d44df89bd1e2e41bc91989caa0df4e4483789c0a4673c5ca6997cf13a656d49c889bd137e181421e843913a2275495492f9119e1ac4a02923326ca5f1c956867725824c6a919c43d13a226fc4de843913aa1ac4ab794d32466580ca4e523392524a3c4d957c7a9a64e4421e89d10872275446794051eea4d94be39233293d5f3ebe789b2a0d756ac0c293f5136d5f3e9ad95b5272226f44df86052fde52e49f9d7ed0c915fbebf697ee9daf2704a9d914d287956d6ada8ed713964fccac7d58f2dc6270276bd5b51dae4fce9f997ce9daf272c76b89d12dc65cb421e916520d656ac8a6943ca0d7272c4d1935b2e5a274476b843d22ca56d48359391137216344d880691fd2555490d4fe99396161c7f4978f25a13b5e4e893912b6a161c2c791db137a26fc30289d326b65cb476b843b139641ac4ea8fa11fc2441c9a74ed793a65cb476b916513953b5e4df95b513a63b5c9c889b926b65cb4b71858d136201a44de914d287a50ec79595ab20d6486c7f485b923fa55944d94fe99396480c5319418a43726f44df860524363fa2ab2d3912b6a5b8c83589cb26b6161c2c789bf134655948b089c71fca5b8276bd72d2dc627444dc8201229a5dd27f3d7ed13653fae4ea88cf1fd63f9c89687d528fd56d64db95b51dae26e4a69906b1396476c9c889bd137e18149f996e313820614ac793a313a210f421d969f13aa527c82f89170d623f643d3957d1f424afc4e453f3939626f44e993f321de10f421c89d113aa20943bc906c9daf534c4e5939126b618b44e993f321de10f476b55b5939656d44d195b52a9245344db89d32b6e4d344e891b513714d364d489caab6b4fccada914d139626dc4de89b32b6e4d344e99205236a26e2902d20513a14d364e989cb137243bc0c291b5269a5512b45cf2b1426))))) (q (q (q (ReplayFast.packedGroup 6 0x40a64e597cf20de57744e4884b13a62704a2a89d1236a26dc3988e491fa63f2caca9029136201a471b8e172eee275497294ef217a514485b8ecf2a06437a8ffc0692bba3584724918723fe50b470b8097011e3bf4803966f1a4a34ec6a88eab278a376482c90e8ac935f3c4e995b7138251544e891b5136e4e444d997ed139641bc8ae91712bba272439895b5137a3b24b2485a50b3e168caa78f9328661804ab09281225d55864e597cf13a656dc4e0945513a246d44db95b5137a3e4ca1986011d9241bc8ae91712bba2724b2485a52a9e168c2cf939113665fb43988fdf117e3adc27784f309f64a3c9d69560a5033f2c4d989c91d6e13bc27984fb25013e4ebe789d32b6e2704a2a89d1236a26f4ada89cb1d9241bc8ae91712bba27244db96490b4a553c2d1859f272226ccbf6873122ce207cb3f8f93288653fc96d84ef09e613ec2b69281a75a495c94094571f4a4284a7996969f2756dc6728cad190a4e448ae863518d626f44df89b325862cf4a84979f2f9e274c4e0945513a246d45f189b725762f4c5f68c0d18324efc63c91cb278e5a94ada89cb2c92169440f94cf180e3edc63a93e927c642bcbed906f22e257744e48ec92cfe5c1caca85bd2a9e556463e91cd27924d0ca6191c7276e34bca6496d30e62358471b86051f264d3c4ea4f939c2e4e4460c950917a62fb46038fb718ea4fa49f190af0d262da47248f9327de403ca6a925527ca4f6c81693c3216e42f49a792e49f270e549c88b4f1f264b2c337901f2ddd49b6adb8ce5195a32144de89bf13664b0c59e95092f3e5f3c4e989c128aa27448da8be3136e4aec5e98bed181a55649c8915d0c6a31ac63e91cd27924d0c60c93bf18f2472c9e396a52da61a4c5b489cb20de45c4aee89c90e62358471b8e492b6a50f4a1d967924da385cad585a50b32553cba195f92c96459c40f94912e0e5db46ea83011ab24d3c965951113aa4b949f78429217a403c6e393fcae8756ac4e984830b824df4a0c8a6513aa5a14210943902d25d0a8aed5b5272226f44df860522ba51ecbf689b2a2bb5f3c4e9939122ba272ca2a89d1137a26fcada906f231627243988605136656dc9f989c1236a5d5c34981fd136e56aca1d9553138e59e493685a50b32553c8e98317269e27548f3839502d605a499d92dd039d474e4de89b723d24a1c21089b113aa3a24bbbc99d259d515683797cf2b6a26f44df945523165ddc4e4518b93a64e4418f89b32e8b1814bf6947b2e8a26e2bbbd391137a26fc30295b528aa272c83789b32b6e5fb4a3d89b92eee26dc41389c11352579c96097d92ead5156adb97cf13a626f44df95b520de272ca2a91711382462c8e992ef27223fc431888b3116218144d98e79241a26a43bf8ee52c065274bb78fc1251e3e44ab5967125ea518c4798f792fe6527ab01c9b32f9e274c73c89cb135215b44df8b3d137a4b0ca8493912b6a41bca2a9171137257744e48ff10d262da4459831d2fea4fbc86386310efe3d7c9068ee51baa33946568c8517fe3064824863518d631f48e693c926865e7c60593bf18f2472c9e396a52da627048c591d325de358445886050cf6580c89b8fc32de65da497a956f28f25cdc96d853111e623dc9728f292f5a3e2487a884b2a9e3e7cba9912f0b56108c8078be513b2565c7068bef2382535490b8f8d1ab23edc92a90371a3e544463a93e51a524fa4ad64f899e523e244ec8f8f293d3e267c48f81114d39e64d997cf13a626f44df95b520de272ca2a9171137227048c591d3272257744e48ff10d2622cc30291971cf243d4a4e94d7285a01a44d891e51f8a3ef43989280a3cb33946568c85272226f4ada97cf13a641bc4e5945522e226fc4dc95dd13923fc431a8c6b18322ffc59e89b325865424bcf8c0b277e31e48e593c72d4a465c1b683712bee2f4c3498b690c0a22cc4e0918b23a639e4a4e94d7169a4fbc8078bef180e3edc63a93e927c642bcbed942d00d218c482791e51a6e271c4d8806500ce385c87a904918fa47349e493432986471c9db8d2f29925b4c9778d6111624a3cab592f52ade14b47ad88f311e223dc4ea92e52ae21cc4a4f823d221e08fcbd6847f08f24df47c19293216e565cb3054d78a76535a8c5d391137a56d4be7906f139645c44df89b92bba27244e088b12b56462c4db882725d2212cbec4ff1937e4e447f897ef13653fc6a5c9390a8ab26e4a2a89bd272256d44df86051fe23f9ca3d4ff1937a26fc8378ff12d16272c4d49232ad171a8cb4589c0a46726fc9c889bd0c0a56d44e5923328aa22ccb1792c717ca5f3c83791712bba35844e48ff113a632146568c6b219a471c8a388d511a6233c47988f711ea567ca6792e52f5a53d460c904918fa47349e493cb28ee4ce4bda8ce516d226cc59e93430e623ecc961979f27de302c86393bf17da31e460391cb1f6e4f1c63a96a527d234bcb6993e3299242bcbed96f5232e43d41b88e17293e5fec8879365201e42dcad494d52a4e49549e193e527b640b2b7acd61195a32144df8c19299e412463e91cd27924d0c4de979f18164efc63c91cb278e5a94b6990c717da301c7db8c7527d24f8c85797db1ab6544469589c92f9e274c18e8ee51baa5da42b68f65242e5bd47c88f7526ca553ca4f56f5995a26fc64289bd0f725bd49ed93e524aa535480797530bc6) (q (ReplayFast.packedGroup 6 0x4da2a62cc85137a0db41b883752bee27246b094c4aadf55bc9c8579f990a31aca2a89b92b7226f4ac294f521965e7ca598c7d239a4f249a18c0b13aa58349ad89d329a6196427784fb251e2f2c89d8bd317da3ee4398920d1102272493e83752dfd3ee663590cd238e4edca668dd50fc6152c9d68fb916d2358c6a696baa26727544de92f509de4a3c89d913322aa22047dd87e2aadf1cc490689c906ea4612954d4d3137a4e44a2a860525524d6c338867f13a610f421c89d525f2233cab791550f764a3c4d952a9937a4aa44e5958f2f52274a954d391137a181478b94d3115a22c44e9843d0872272c4ea92a90d625b6c7f58f6d2e165df2a2ad14d28a956ce8b895b2a0df26a44139238a8ab26e4a2a89d1139641bcbe789d32b6a4e444de89bf0c0a26ccadb97ed138246d4b1b89c724da5b6ab1bd6372b563b5a936d5b7138251544e8926d2a76385cbe78e4928aa38dcb2494db22ba45c44e9906f29de4654a1c93d725ca42f4adb89c11baa5a144d98b3d25fe352c78f89d1236a26dc24189b1234640a4aa1848b08fa34dcaee8d6119ca32b464289bd137e4b0ca84979f17c64aec5e98bed181a55649c8863518d631f48e693c9268630649df8c7923964f1cb5296d30d262da48b98fb718ea4fa49f190af2fb6356ca8894c3238e4edc69794c921ae27247b489caa7af5f3c4e995b7138251544e891b5136e26cc4e5906f22ba45c4aee89c90e624e444de89bf0c0a1ac44ce84272ff25ec487c859912fa5d2428c8ee4a9df536cbe7906f22ba45c4aee89c913662cf4adb964925fe560c4e989c128aa27448da89b7091611f44e587311c6e39249c889bd137e181487a94ef217a4b94358899d25a225ec9eb93f6a9df5f3c4e98c85137e32b483789cb28aa457459e89bd13664b0cadb8ce5138227448da89b717c64aec9c88693183218d463595092f3e2f4c5f68c0d2ab231f48e693c92686530c8e393b7277e31e48e593c72d4a34bca6496d321ae2da48b98fb718ea4fa49f190af2fb645c4aee8d611ab65444b24848325fe352c78f94db1baa385cb4289b1234640a4aa1848b08fa34dc4e48f699ed2402caf2902729de560485b82ff1a4a448c96590071a765da4b0f8d57217e22fca67959a9ed356dc6728cad190a26f44df89b325862cf4a84979f17c626dc95d8bd317da3034aac93910c6a31ac63e91cd27924d0c60c93bf18f2472c9e396a52da61a4c5b491731f6e31d49f493e3215e5f6c6ad95112b6a40747b494092cfe410480794d524aa4f949ed902d1aae538c45f8f5f25d217ecacb54e3995a26fc64289bd2fea5da4acd90ad2e81536ebe7906f22ba45c4aee89c913662cf4adb964925fe560c6a589d328aa27444e091b5136e120c4d8848b08fa34dc6728cad190a4e4431a8c6b137a26fc96195092f3e2f8c95d8bd317da303460c93bf18f2472c9e396a50d262da48b98fb718ea4fa49f190af2fb6556463e91cd27924d0ca6191c7276e34bca6489cb0e6227544ce94db21ea4b442b193f6a9b72754b0689cb133a5f3c83789d31e3e51544e89543138246d44db95dd139238dc72494db232a50e418b8dd529c656acbd89517203a572489154e3a13e0fc4a7189bf137a275435892ef24e23afca6c8e8b1d2a427278fc9d306da3c7ca1c52ffaf9e274c4e0945513a246d44db8d3719ca32b464293910c6a31ac4df8c19137a4b0c5f192bb0d262da48b98fb718ea4fa49f190af2a125e7c5e98bed181a556463e91cd27924d0ca6191c7276e4efc63c91cb278e5a9469794c920de45c4aee8d611c6e392497f836d28720f6498389d4a5ff5f3c83791712bba35846728cad190a26f44df92c32a125e7c4e989c128aa27448da8be3136e4aec5e98bed181a55649c8863518d631f48e693c9268630649df8c7923964f1cb5296d31ab2544424189b12346550c69b869316d245cc7db8c7527d24f8c8578d2b2986471c9db8d2f2992272471b89cb1c92375497f91ff297e443caf292e5117e3da4a0490bd2fea5da49da90ad262145cea848bd317da45ca97fd7cf13a651544e889b12a8633946568c85137a26fca84979f138246d45f189b725762f4c5f68c0d2ab24e4431a8c6b18fa47349e493432986471c9db8c19277e31e48e593c72d4a34bca64906f22e257746b08e371c922754b0692ff2a2d468e18e91a2a3ff57746b097db1aaa41c4b698d592a2226c486b8c1913a638dc4e88e491baa47fc18e831729f24894b378d251a76354475593c51bb2416470b90e8a44b375469596d31ab254444d8806916d238dca8192cb200e3b74b0f92252392514492a94ef27ca2754a5e93db2d525834b8f54f9936201a45b482ff2a064b2c8038edd2c3e48948e4945124aa56049f28d2527b634eca7b8d51217e53e49e28dd91c2e43a2814d7cf13a656dc4e0945513a246d44db89b32c92120c4d880691d96122c23e8d3719ca32b464289bd137e4b0c59e95092f3e2f8c95d8bd317da3034aac939122ba18d46358c7d239a4f249a194c3238e4edc60c93bf18f2472c9e396a51a5e5324b6990d70d26272c83791712bba27243988d611c6e3f4c7e58fcf10965c1caca94cf1ab2301ca888fb718ea4fa49f190af2fb634ac6aa90711baa47fc8d2831d062e40a417f8f5f2a06401c76e8e9f283a4e64a2b90052e76495c7fe86ad202d) (ReplayFast.packedGroup 6 0x4f8c85789d507ba4b941c183bf2e26546471b9215217a306477b8dd5238a42eaa23c56713655296a1f882729495ade4ea843b137a07dc8a696c6ab3b26f44ea843b03ee4534b634f019396274c7818eff13aa57941c9843b204e3c044df823107ba440c78993a71e1a3c445e49383229a5b1aa52d43921ea26a494e538393a627544df83dd046210ec10089b727060efca1c89b9229a5fe483753e1904e48348a693e0a707385c4ea843b137e08c44e983dd21f639249728e37217a42dc4dc8d1d03fa54ec69b89c703ee32144de820117c626dc4e989bf07ba10ecb659383294a56741ba917113921cc4b5b53839dde4e0ab65c9b30ace26d29c1c9d3137e0f7411895b7241a0c7418f89c92d6e45c4a1c9309200e49840b0914d25dd5adeadb8ce5195e31ac7ce89bf2b72302c59e89b325864304ac293ef21962f4c5f68c0721ba31e48e593c72d4a34a469f94b318fa47349e493431baa43348e393cb299626ecbf695e92a9e4b44b5b9123215e4f8c9f48c7518323edab5bc7d91b913c064e58e4913a63c0c77f89d52bca10ec9728f01204e5adc4dc8c1919ca4e0cb6593912002511c3498a4b136e2f8c5b491eb03fa07dca9d89b3167a31ac4de8c8528aa34dcbf690cd2bee4b0ca5b83dd2b7256147ce91732a1245c41c183bf2b66497470b904918164fbc6ea8fb717a65d9471b936121fe58d418f8c7d277e403c63d8bed136242f40af821904ae27246b091cd241642dc76e970727a24f3404796af212947ae21d914d22b55b2e4da856713654e0e4dc96b71396274c7818eff13aa57941c9843b25ca409c87a837513924e0c118867d07ba19ccadc8b4f22063c4c9d38f0d1e222f2468e96cb136a1a4c4dd81fd070a47acbec943ead9753d460c90491372274c1ba8d61139243d4b5b8ce508764e44a238693136e2f8c5b48f9d1f66302c5e993bf17da31fc6038fb718f64f4cb6581fd03ee54ec4d98b3d18d626f46428d3718ea4b0c8e593e927de4f34b94900f26865a94a5796d31a5242bc69f93c3104e453439893e1aff250629e1cd251a7641247ce8c0b277e31fca6194f51f662f4c5f68c071f6e31ec9e993d1276e532c8e593cd26864e444d997ed1c2e39244e98e37217a42dc9e197072c6a56cc8c3920d1baa4b4489187d91b915b2e8a6915aa707274cb5b89d5270651540fb914d2d954e0e9c189b4a7774124a7a8fb327de431c8688c0b277e31fc9dd8bef180e3edc63d93d327924d0ca6193dd276e535492a8c7727aa4f1cb528d2f29925b4c9ec93e12776535492a93e522ee4aec64351a7ab1e272aac6d58d234d5c4e8b89712a2b74004a1d56c7ab6e50ea9c4c6112711542e88c950aab1326ecbf6942aab0f27443bf93912fda26dc4df95ab2b0e1834525942b272256244e889cb104e51fc8b08731241a2724b639196ab0f26fc4db939113a21dfcac495ab2b0e533cbf68c6b17c632b48ad95b328f64b9cb4288b32f5a1a4c4dc8c1916d24e04aee90491f66272c70b8483091611f44e48d6118fa433c413906f0e6254fcbec91cd181651148cb8ff327924efc83a831d1dca3754ba9936b268631e4aa897f52ed23d945e990132396565c5f693b12e524ff4b5295112da63562800c23904625152bd4d7a92b6e270283bc8b120ed5dc60349770af535ea44e9958f13955ea66ea89bd27225ea480094b9272226f421c89d5087a4be489d860913723c5cb9797a9119e272ca6992e72efa58ac4db88271d2e16343e989b100d2480ab15d5b719ca26e40c29391137a10e44ea843d25f244ec3048f172e5e4b9c8ed87bb2c561f1c3df97a922e238d44e5958f1c92545ca6988cf280a58349548caf1ee65d6c7e789b3167a1dfcaba91d12f324a3c89a8e97138e34dc8b38eb70d762f942b3856d0fa2501c7948b69290a5314a07956720f62724aa7938eaefb275442f885712e225fcbbe95c4a0034e444de8f172e5e10e421e8e351396563c724951713aa233cb0692f91baa4aa46579001225a5d7c97395790d523dcabafc9bd272252e4bd44f7399ca45bca2a89b92b723c5cac28c85137a31ac973935728b63dcc4db8be51362404c60c81852ebe27246b08b3d215944b69c889bd13723c5cbd48439087a38d44e5958f1c92545ca6989d5119e5014b0692f9255251548f8927d225a446435d86bd2a8e1aa4ab78ce5229a5d6c4928ff52c564b3ca4f927b260a26dc5f28d3713662cf448192692f324a3c7728f490ace3adc8c28b691e525312badd00d2e361dfc4d95001a72226f44dc97a9087210f471a89cb2b1e3924a8b94d313aa233ca0292a9190a1824303862923e249f4896864b0d5219345e58b2720024034b8d877f1365400667289cb223255bcb068dd5272224947fa90012eb64b3c9828d4d0fc63b945f28d370a9a46145b48375167a4762bd4d7a913955cbea6989bd27224d6c4e9843d0872272c4ea92f9119e5014b9786210c12181c9a09611227640348f8892524f95cbe9ad89d3139626f49c894d3087a10e44ea88cf280a583497c8e491c6a545c6ea92a9195e51544dc95b92b0a53d464289b3167a56dc961877f2aea4744b9793ef19ca3d7c74b8d3722e218d486589b717ca31ac0c291330d765e7cba3914d28ea3ca47a3854b16d253147dc89c91ac2306490b4fb9a6b6274c4dc9391063e01c48c2942d042e))) (q (ReplayFast.packedGroup 6 0x44ecb44957d2db55b26b64939113665b34a6993a32dc6270445689d10876275421e935b25623c5c45d89bd251e5b6c8399746a5e75b8c4e09607272222b44e896cd137210f4a6993a326b608ac9fc92f3221249e2b64ca47136541ce9c888ad13a25b8c4e096cd139610ec4ea932f0b8643fc2e39072a1bb4e4445c88bb2dc62704b0390012f1558264ea89952c1146a69df91a921b95b36b7189c113964594b6695ab229a50f2b66d14d2d995e2e4d1978b13a95b364e589a3272222b48b896e313824594b6689c72cf2449cb64945511724e8ca1d960720025a644ea913123e249ec3eb948ea2632704a1d96072cf2449c4de93910c0e44c44db977513715b36b7189c1139645949d189a3229a50f483589b8ad934e4445689d12dc627040fb96c9229a5b32b64c9d5132a45344ea96e313824e4445689d103ee22e445d935b2d9250ec4df960727f2449489392ab21163d3cbea957d2db55f568f889caa24b5b8c4e09391115a27440fb943d22e24e8c8925557aaae272abcbc4f12f2d4e8e9d189cb2faa24d49c888b911763f74b7189c1281a44fc0fb921121ea4d6c8a692c12d9a5e1ca9c95ab2c4e4ae44e396e313824d6c87a940d242244fc0fb8fdd27225f5445d88b9126a272c9d192c12d9a54e412996272b56275442889c9109225344569171266a5b0c8bf92e72d0e4914b4e9167111a59fca20861329fe5b728bfc9b900e24e448ed93612c6a45fcb808149204e569c80556c3adc62704a06913f03ee26e4b6689d51fba4b049d189cb10a2272403888492faa253c9c888b922e2484487a935b137e5b0cb4091f12cfe409c8fb908725ce476c9b0858d2a5226c4139949722da3c8c75a900aa10f1894b4e9086aa7327049c890ff28924b9cb03822b2f014cd6b7189c1281a44fc0fb89b92d9a3f7496089cb2faa449c1d583ad073e4cd4a24822b2a714cd64ea93a3136626e44e58851139201c442497d5126a4e4445c88bb1fba5b8c4e0921121ea4d6cad59627266a4b9cb9e84831d9626c4833928510ee3e8a942c9d513964504942967f0c2644eabc3d6e31382503489f81f713725b344ea8fdd25824e8c4e597d5126a4e4445c88ad22e248449ad96c7287a5b24bba96072b5626fc95c96c3138e47c4bc3533593aa272c9c8858d265e26c47f49285266a44ec80d9640a74726e44e5885113924e44bea88b9126a22ec7ee96e31382503489f90f526b626dcb1393a31f5a043c8a689c103ee5b34a249607045654b2beacfdd2faa26ca7eeca6313955f56b7189c11372503489f81f7242243d49c8935b2faa3adc8a692c12d9a50ac7b89471139627548ed8fdd2d024e2432b8851109247c49d19107139256acb13815f236626dc4e390f1102a3fa44d89437267a483cb1c9069062a5632bead14d2dc627044dc940d227e07dc90890f527224d6c96096cd28563dc4a3889cb13aa476c7ee938910a25a048f893a3220e2724ad5962702be46cc4db89c709063fa4bea89b1267a469418f96230196574cb3e9212a27f2744ac789caa4234e44bf689b2a81b50344dc9391137a5b8c4e09627136e48444e495ab136644fc99689cb109255b2a06c9b3281a272c4de913f2dc627044289719137227244db932d28d95036b7189c1227e26cc4de89cb10925034b8c888f20f944fe9c8913f2fda26ca89fc9bd2dc627049c8935b136644fca6997a913a210ec4ea89cb109a464cac4936325ce22ec49a86072276541a8c9d13f13725b8c4e097a913a2272c42889c900e22124426843b13aa534c4de93911366515487a935b23b64e8c88395ab2c4e4ae4ab68e89136e271c76585c72faa26c49ac970104e63fa48fb949723264cf47789502a27f44fcb7189c1139645948a696c6a27f272c9c8913f2fda26ca89fc85113925b8c4e09455137a43d49ad913f2c4e599c9bc89b1204e516cb40513f937a4e444d989b910a227240388849109a298ca2a96e3138244fc4e8900113aa581c87a935b136e57349ac96ed26ae55fc8ed9361272a59fc4d895ab2baa094ca36920325725f54b108edb138e540cb808ee8addb21244268a6326b64d5cb76942aaa7326fc49a9391117645c44ea885113922134531958f2dc6270487a935b2c0e094ca9c93a31f5a54bcb3a8f072ca1496621e843924b22742a41d4831e1e41e2788cbed17de2f9495d900ea24344844ce89ca9e033c044e98f111e1a0e144dd959d0c0a5c4cbf689b29e1b275421d8f0d136e08048a696c69e1b3c444ea83930876274c1ee910306f63c3477f8f03274e3c044e5959d1dde07f499594a49ddf5cc44dd89d50876274c1ee90fb230e3bbca1c90f522063b344da93e1287e510ca9d8edf1366271c9ff97ef23b616344d889b92a0601a4bb897891d4a03c497d4f1193aa0e4c21d89d307ba440c7888d1d1e262f2470b8eff1e064e9c87d8f0113963924af292e5195e5adc8a696c703fa08040fb953b13662cf44dd8c6b136e2f8c6428d3725864304bf690cd2ff23e748e39357288e26d45b495852b6e3ecc9f78ce517a6403c9db8bed238239dca658c0d21ba31ec63a955918fe4f4c8e593e927924f1c9f193432d4a42bcb698d252fb634ec6ad8d5721ca4854a1c918723c643d490689c91ac250649f0967f1c6e5c1c9aa90bca42b32bc8608fb317a62fb4ac293ef201e470473b8c7527d2) (q (ReplayFast.packedGroup 6 0x43349e893cb299a435c695838113aa08c47809115077e38dc9728e49217a0f7421e83a921f626ecbf691712bd20e0c6ea9765136201a4a5386052b66476c2c7944d2b2a385c12b90b71d9e5dc2a53d0c11f6656e460c958527de4f6480794af215e0f741188caf294e5f0c89c8ef72b6640b46ab8e1721ca42ea881c38113aa08c4780911507ba10f41d490fb220607dc4de8201136e07f44dd89b32fda45c4af483b9077a0e0c95d953b22a64984a5397c31dee56cc803858d0b1e3b9c4d892a1139658848ee959527062054b6580c726c25fe47d357e5933a5ec2a09d00724c6504ab71d6e31371469e4dc96e3a29a4e44b7189c1234e06144db89b3167a5f949bf8dd52b564e8c4e589a327ea34dc4e3958f1c6e2744aea8be303060624b668ce526b650ec723946f2ba246943d2879d0f4e590c8848b69228a27246b180c927f25b1c21d89d52a2e583448b89bf2ada26f4643932d1d6e5e5ca38929103625a0aa38d0c11f664e44635947127123af2996d6e31382469c4e5958f13a257549d196cd134650eca3787a713924fe4b63843b13aa06144db89b32fca56ac9ad932d2b124d747b89646aadb4dfcb7189c1234e272cac789d12baa4e8cb6689a3287651bc3d389c927f25b1c21d89d512264e440c289b713665f94ad5935b2ad94fe69c896e31382469c0c289b713665f949bf89cb134656ac9d1935b20024fe4b1f89d5137a55b6ab69359265a4d72a1dc9b326fe469cad593a32dc627040c289b71396268c9fa89c72b1e2744aea843d1286456ca1d93f92c7e27544de8e892cb226c4b108731241a5ae2bf2d3912fda26ca9bfd6e31382469c9d189cb13465b349bf97e50fba4e5abf2d14d2fc9562699685c72b115f96b7189c1234e272c0c289b7103e4d6c9d189a32d9a4dfc3d389c92fca1eac3d2958f13a2447421e95ab27ea271caea939122b64424a1d960720ae0bfc1808f6124c65e048d55057adc627048d389cb2b1e2744b6689a32746447421e95d52876581c9bf964320ae456c4ea8185136e207c3d2939126b6524490c911f224e4aaca3896090c2647c28d3d14d2dc65b349d191a713a24ac4a1e95c323e6534c3d2946ea5635b8c4e08a1d22ca272aae1d6e313825b349d1935b287a570ca2494d31e2e27548d389d123e651bc88e92b113661e9c884891727f227244df89bd04124a3c8d0942b23b64afa8d0d6e327465b34a1e94d3234e27448f989b3272251bcb2191a52ba23c5c94381bf23423adab66d3a32dc627049c8935b22e222b445d88b913a25b34a6989b9143a10ec21e89d525625b244db818520d649e499089c900e23b1c4de914d28924424b2196072afa08ac9799609137e5e0c8d5913b2012449c46c96892b4a48b480e93691db20dbcb4794409d8f45349ad96e313824e4445689d12d9a10ec4ea93a3087a41aca69927913725b244db81852562272c50e8f17117222eca2491092c0e55f476397a513653b1eb6689b92dc62704b6489b7030a4e4445689d1143a512483594d3274610ec4ea843d26b64ac44e588bb04564bcc4df913b1d8d5e9694789d528aa5e94ba480b528c63de48f887d124f941aeb6689b92dc62704b6489b7030a534c9d19391115a274421d89d5087a4d6c9588a1d1e2e22e445d8937122626cc835928f2db656ec8a694492c0e55f4ba4922925ea57cc4b6948724ce1f8aaddc9b70eca56ec7509008adb75b34b7189c1272222b44e8843b13aa26e448b89bf2d9226dc0c28a1d04564534a24506badc627049c888ad13a25b3421d89d5122e26fc4dc96c9136e061450e89bd04564534a2456c9a72222b44e896e313825b344e5843b13aa26e450e8f1729a622e48b893a326b65b24ad5825320d606144e396db261624dc4898917136626fcb2c873113924d644de92950c764cb4ad196ad031a50d4a2e96aaa52b56ac4e59391252a47c499788812fc14a5694a89cb0e622724bf289bf2b564e4495b929d284a2054b20963525ce496cbe1939d02c2490a9acd391139655b4996935926ae5d8ab6dd6e313825b34b64825f2b564e4445689d1139610ec4ea89b9087a3c5ca6988b911764e8c9ad92792212590c06496db137a5b04bc592e726b2597c7f4578ba9724e42b60c9d50c5218249ac96c0adb74e4445d88b92dc6270445689d12d9a10ec4e596db2f16321c3148c6b271210f49d1935b29a65de45b489d52642358c4e489b92d92097c93c9109030a2f8c8358d37138e060c0c482532b564ac471b8e472a2e58346ea8ce513662cf48ba91451f663af430687dd269d3af686790cd137e32bc75e95852b72029c8e3929327de302ca5993b72996431c63e8bed239a301c8d493c918f24d0c8e58d2d278e350cb5290d71a5234fc6ad91232a2242bc9af93e31bb24fa485c8c7520e239dc6aa900f2d222f2c0978bc8af171824303864f2f155b6e9ad96e313824e4445689d12d9a4e8c21e94d324f23c5cb6d93912dc62704b6689b92d92097c45689d12212590c06495ab139610ec4ea94d3265e1f747f456c9a72222b44e896e313825b3450e914d28925b24abed391139655f44de86070c124372abed6e31382581c9c888ad13a25b344e5843b29a622e445d822b27f25e02b64d3912dc6270445689d12d9a28748a694492c0e10ec4ea8f1729a622e445d935b2d9208ac9fc92f32f06) (ReplayFast.packedGroup 6 0x39fcaa6947b22224504b2a944510d24dd47ba949d1e6e3d0c2988fd528d54446888887725355546adb8ce5087a4f64b638ec9137a08ac6568c87183226cc8b8831d062e554459e89bf2a1226e4bba8be3219e4c5ca1e95ab063e27248ad89d5136e5f947e68fd1299e302c9df8c7f239a4f249a1916f17a62fb46038fb718f6472c9e396a51a5e4e449c38d372986471c9db94cd138e5fb4ba49165031208dc4ce960d1ac237549068ebb2dc639249c297bb1c6e59e4a4895171dc64b2c2b393ef16d2403ca6a925518ee4fa49f18faf215e31acbed8e852a42448c99d8d4b252639f476e4ec9937226cc9c89171063e272421e93d92b6e456c4ea943d2b565b1cb0397ed2eea26dcbf297490b32181c76494452b661454888866ca2e356dc8b889b7236a26e28b8d171087a4f64adb915b13aa50f4ad596e326ee43d491889c7230e0fdca4897bb0e622724aee89b8a6ef10f49ec9377137e4e444d995b722b62754a1e97ed2dc64654ab191652bae4cbc9b097d7138e26e40af882b133a480a9bbc9b3087a4f64adb943d2b565b1cb719377232a4974ab1820b2bae4d844e39553236a26e29bbc43d27b256dc8ad89d5287a56ac87a9231138e461c9bb91b5137148c6918882b2f754ddeadb843d27b250f487a9391136645c48ad89d52b560fdca4897bb26ee588491887311362271cb5c89b8a2e310f49ec95b722b62754a1e95ab2d8e581c9c8917123d253fc115957321ea26749fa89c7230e0fdc89085871fa54486adb843d27b250f4ad5957322e2456c8904fd3937a3f347e990f922224ba2890c9d5224226e2ab9d4ff23d226cc8b895b7087a4f64a1e95ab2d8e5b8c8ca925d2ac6082caeb93612ae553fe9c889b322e253fc21e93d92b6e456c4ea97ed2dc626fc4dc934f21ea4654ab191652bae4cbcbeb89c7282a20ac4ce9202a69f56dc9ec89bf137251549c889b322e210f48ad89d5287a56acbf696e3133a4fd49a789c7203a161c8b2919520de4b341ce9678a69f56dc9ec9391136610f48ad89d5287a56acbf696e322424d3c8ca97d722c947a6adb91b51371461e4d9843d2dc6461c8f495d6a2e356dc4db91b5137148669068a471dc952aea5589d0abaf26ec21e93d92d8e5fb480089d5133a575c17f9219045626f48b895e92f9a469cbd889c9249226e492e8071041a159ca165219887a4f64be696c7200227544df945522ca0e7c99797d724324502aebc43d27b25f34b63900113aa469c4dd97ed2bae272493189bf28aa15bc8789165046a08dca1e89b123b6161c0358273137244840c496b924ba4d8491782d525e23be4a8152638706498caeb89c90ace50b403889b8abaf10f49ec96c7200227544ce97cd13765fb48b8900113aa26ecba497b122ca57a4aeb5165a2ca5462878d17113765fb42c690f122cb292cad953d9a7b256dc672574993961cc44ce9748a7b34f6421e89cb22ca3924881899d03fa26ec10089b72a7607dc78089b52e8a27246b087312eca4aecba4c587265e5ec496895ab21ea43fa95dc9cb137626dc4d989bd25765f942cc8ec90c0e1454ba452bb939634dc4de89b725762f8c7ce8b69167a26cc96190c11f662f4c4da958527de3c446069559235231fc63590cd201e470473b8c7b27a64f449db8c8523964f349a194cd18ea4fa49e796a52da6435cadb8dd5297e385cb0689bb2b5617ec30089b9183256e4a5790af2fb634ac6ad95111d6e11f42dd85152e92181489c951d216e45342b192ef2b2e4004bc6903929793ade4e589b713722924ad58731136a56dc4ce8e172c1a26ec4d997ed1d6e50c4764914d0b4a4934aa792ef2ee2555c8009605116238dcae0576593962724398899d03fa26ec4d997ed040226dc0fb89bd13625d94abf858d090640ec2cf85990b4a3adcafd954f09e613ec2778a490c02555c9d6905d117e4a3aba2c9b91e0226d418f953b1a6e07dc4de8201136e4aec5f18f9d16d22cf44d992c321823ecc5e993d92b0a4fbc7888c0d2ab246a463f81fd18d6433480791c11cee31ec9e993d1276e32148e593cd2686533463a93e9279e5a94b6990d71baa10f44e591651c92440cb0689bb138e0dd4aee925d22e20efc1ee83e32eca38dca8b89b12e8a32bc9f190af1a565814a819336ae8b4974ba2821b26c13c062b389b2a7b326cc0fb94550ace26d2881c1f71366440ca2a85671369440e6ea92e513aa2cf40fb89bd13664b0c86081fd18d6433410089b725762f8c7ce89bb2fda54ec69b89c7190a10f411883dd220626e4adc8c0b296631f48e693d127b23924780918723c652dc8d289c91ac243d41b892cd1396385c8259115203a422481995b72b0a5a1418e8ce527de504c9db90cb1daa0e54b378bd32d5e532c5f691a9180e31e48e593cd268634b46a18c191f6e5ca463a96a527d234a469f8d5b2a223abcad597d91c6e4c2485e916726ee5064a04921d2762163ca57947b215e3f7c6929123280234ec6ab974129ee4b9c2a9967a9d5f4bbc06280d304523abca5650339366159c4da53d9887a45944e55103937210f488191651395440e4e581f7190a07f463589bd040226dc95d8be31f3a56e4a598c7d239a302c60c93bf18f2472c9e69103136a56dc672934316d22cf44d992c321823ecc5e9958527de3c44b9493d9201e52bc81996d3215e5f6c6ad953b1a6e)))) (q (q (ReplayFast.packedGroup 6 0x3e5caf75085a3b65dd478b89b929564e448428a4b28f54be64dc94ab030a56dc4e0572dab6e26e4bba93d913a25ea4a5589c1030a07d4b03914d28914f66bba96e313a610f4adb89c0aeeb5b8c4e9977513a2272c9ec972caeeb47dc4ea899b2eea26f44679391137252acb7189d3139656dc4e0818527b24be4a0289b30efe45248a6943d25de581c89a920d2e695dd64dc94ab2b6e27040fa914d2ee944d68fb89d5226a4e42906d6e313a648348fb89d527b227444de88cf133252ac9c890eb1dca44cc3df976aa95747dc4ea94ab133a272aa55d4ab2b6e2702b4dd1f713aa4e444d8969b2b4244eaa55c9cb23ee27544db960d1baa56dc672939113662cf45f196e313a64f644e88e35104e57b4a5595e70efe26f464388b11166582cac29175137e567ca3f95ab0c0217ec60c914d0ace52e45b48c6b1f664b644e48d610e6232b44df94cf209231f48e693c92686530c8e393b7219e302c9df8c7923964f1cb528d2f299247dc4ea96e31c92545caa7916f17a62fb46038fb718ea4fa49f18faf215e403c74293ef2b322c9aaa7d54f2aad4b664dc89bf272222cc45891f72dc6274c18f939f25b201c41ba96fb1d5a50b48c28e991dfa464474391191e42427c1f883f329c253948628e93017951fe4db947f0e624e44b7189d327b226cc4e888272bce52e4635856716d222c48fb89d50efe582cac289bf299e57b4459959f195a38d4b068dd52b6e339459e8be31c92545cba496552f6251147d4851518323de45939013277551fe4d989b70ace4534ac289bf2dc6274c9ec89d1104e4e443bf947f2bce22cc45891f713aa57b44e4831f137201c4a1691912472271c9b6938722c148e6b7189d327b226cc4db89d1104e579c9c889c9063e26e491c9185223256143bf947f116247dc4ea90ff288a3ea44d8933d22c245047bb8f7512f25272ac2c9b72dc6274c9ec89d1104e4e444d995e723ee2754a558c87137a38d4b068dd52b6e339459e8be31c925614a7a822b1372545c91f91c5247246148a6856729722da46358fb32fda27246b18071285a085c109821d26c250cc7d492650a2a26c44e38d37164e562c16b8ebd03063c72bf6c9b3136e56dc8fb89d52dc6274c9ec94ab238a159c5b485630ada4e444e888272bce52e47248e352a2e26e43bf947f190e57b4b068dd519ca5fb459e8be30e625d24af096552f624df4a22926510d211f428a916f2fc23ddcb7b932f1ef234dcacb8b27275a518c33e9002a38b5b8c4e993d9272226dc4d991f713aa27443bf88272bce22c48e28c192092530c2fd86012b5648fc7248e352b6e52ac4de822b2f9a545c4dc958529ea51fc4598c872c1a37546728b3d17c645342b394b90ac651245b48c6b1f563ecc63e90d117da473460591a927a231e49db91cb279a5ca49a196a51a5e532478e89c91ac21cc4863885710ce25dcba987e30f364514a084f1dadc6274c9c8807106ea4b6478e942ca18f56dc67289b7136647dc4ea96e313a64f64a558c87272227443bf960b104e579c8e28c19209252e46358c7d239a5614a7a856716d23eccad589bd04564534a248b3d1f5643446058be317da46a463c91cb279a4d0ca6193d1276e5f344dc97292d4a34bca6485630bf6180491f8e491c6a545c459873125a243d4aa7918522de0f8c8638d6100e2544c96c50c7ac1a375459e89b317c6431c3f1879b0e1e444c6a69046a18f583459e89b317c626dc3e187bb222650469f7900f282148feb718e4913a64f6471a91f7136e26ccadb89d5295626f411597cd2a2e26e49c889d10efe582c41395e7238a5614a3f88b3190e57b4b068dd519ca2cf45f1831f062e0c74906921913923584a3085630ace52e42b687c312ee4fbc91f8b6918d6450496890c7219e433460c85fb2a9e2fb460594b322de46a463e900f18f247348e593d1279a5ca49db93432d4a34bca649411a822560cacc93752e8d5f36b7189d327b22744413877f28fe47dc4ea97cd063e48644e4914d12ee5fe4af0565d93aa5974b4d91f1201a44ec92851358f7e1eec89a51f7adc6274c9c889cb23ee400421c93d913a243247a089b72f9a209c90689a9229a5fe49be90f51f3e524c4d94f41a3ee5b8c4e984392b6e45347a050c9a19256aca2a50c9adc6274c8fb8439200256dc8a692eea8ab5b8c4e983dd28aa47dc21c9001219207d48a696c6a19351544e596e313a647dc9ec89d1087240049c889b72f9a209c18f920d139226a4b2a914d26fa450486492c1109626cc59e95b722ea48643bf8ce525de2604a3f92e522c64ba46439586a3ef56dc4e04f77936e161c7bb57cdadc6274cbe689d12e5a47dc4e54f41a0023d048ad57cdaf9a56dc4e057cda29a5f344e5970f2ff25b8c4e9919720de26e2b87d6e313a6400450d89d52e1e5152be6c9cb232e5f34b7189d320de26e27bbcf772889465eb7189d32722465c4d995b71382272c9ec90d2ae1f581c9c893d913a22664b71822b137a5c3c467922b20ee542c9a54fcd93a23f347e588b123114f668a693d8a3ef45349ec532f9ac61c4c6b0505b937201a482d50ff93920c7c9c890ff0b1a4cbc4dc95ab136247dcb5c53d9a72226ccbf695b727b210f4b63943d22b6581cad589d522e2469418f920d1392267490c87c30f8e3b244de822b137e26e4bba89b72fca5d248b2860d2aa2) (q (ReplayFast.packedGroup 5 0x26cc3bf939113965cb4a1494d323ee27548428f952c0e26c482d837106da497ca4397b3104e22ccaf693aca90f4f644e893912eea5b8c4e989cb2e5a26e4a5594292f5207d40c294d323ee2754b939487138e459caa2924f11664eb69d69330ac0f581c9ec89d113661dfc9c897752dc6274c4e5972d137252aca1497a903ea0614a6991f713aa5684a03933122765d1c3cd93ad22ae3ed494195ed2232523c413918511060dc4aae4f95a10a5dd49ec89d12f5252ac0fa95b713720614b7189d3229a512411589bf2c0e4e444d9877f2e36272cb9691f713aa183c7ca89b12a0a501c7ab97470b1a4e2c7aa9727124e047c093949d259a179ca274f95ab6e3394bba93d913a25ea4a5581f513720614b7189d3229a51241158cad1832564c8ba89b30ace2da47d997c1262e4e444e594d30efe3f34b8d89bf299e302c9df8c7f17a62cf47ca8f9b228a5c849f7900f17de301c7db8c7b27a64f249a1860f20364214b1d8d6129864f749db8237046a581c7248e3523ee545c6ea89d52c1a416c943806906e20db4635942d289a31d4743853522024f54a4e93c7124e5a948068d2f203a5324862815b29ca02f477d8d4b1d0a42bc9f193e92c3a321c92c8be49eaf4e4430797752dc6274c4e594d327b227444d9877f1f9a5cb44dc94ab28525ea40fa81851e2e47dc4ea9505280e5d1c7ab957120b6011c03490f506e25134782910120de16fc968946523e1501ebba96e313a6272c9ec89d12e5a54149c897a9295607d44dc8185280e120cb2690792b22520ca49811f298e4b348b59184a10b56dc672977527b22744bd494ab03ea26e40c296e313a64534a24822b195a3064ac991751366159c5b48fb32f824c5ca6193911396534c3bf8fcd2e3626fca678c0b277e31fc9ee93b717a6581c2b68b3d1c9238d48fb95171c2e3754b9689d52c1a52f485e8f1723b604340859085136231ac4598c792cba4f4c9e4934325b235848b28f9b2e4245149d8930f17de49546038fb718ea4f549f393c727c65a9485796d31a5e34aca64919b23da4f6c22791772ae2120c5f25165a7224f644e894ab1372042c84288b3021a26c4b7189d32eea3c5c8ed9165021e272ca69877f1f9a47dc4ea972d2852158cb8d97a903ea0614998913b0f364eb4af795ed119a44644939167291e460c806886710d20db49d0925f23aa55c296cd39127b22744459977529a626e48fb96e313a60dd496c8f9923095cb64dc96e313a627241ba831f2eea4f644e897a91e2e534ca5591f727225cb497c9715273e476c4d995b70efe2704b8d81f52e624534a24822b137e4594842918311664b647ccd1191f32) (ReplayFast.packedGroup 3 0x4f9c9f190af23da581422784852ae1512eadb8ce52eea4f644e897a9295607d44dc81852dc6274c8a69449045632b460c93911396534c4d9877f1f9a5c6c4df94cf2b2645d42b38b691f665f0460593bf17a62cf4b969085080e416c90c969b063a0c5ca309041201e2fbc6038fb718f626c4ad097f5261e495463b93d5278e5a94a8284031c9238d48fb95171baa2754b06944b209e03549ca972703a607848df8c8718d63fda9cad6e313a652acbba840720b626c4a6989cb136648649ec89d10efe26e40c28f1723ee27549ca97b309063a74ba35085aeea4f644e897a9295607d4adb89b9030a5b8c4e9914d2892))) (q (ReplayFast.packedGroup 2 0x42f478b8c19229a159ca248b6904563ecc4df8cad2f822f4ca6793171816530c9df8c7f27ba4edc84291a5063e0c5c18e840724323584a30905b2d3641044d8900f2b4254145f793312fea301c80d930f1f6e401c92a8c7b2cde31dc9e993d527924f1c9a196a51a5a5b4c69494c921ae512c8ed810b18d6) (q (ReplayFast.packedGroup 1 0x5dd4b7189d31396534c9ec89d113661dfc7e6971b2b6e3394bd49175167a392471a91f72a2e385c6ea972d137252aca1481f5030a2754b069593297a) (ReplayFast.packedGroup 0 0x26cc2b389b5272256dc4e05391a722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000010010020000000000010001000000001000000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000010010020000000000010001000000001000000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000010010020000000000010001000000001000000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 60, 96, 112, 161, 172, 184, 225] 0x200000000010010020000000000010001000000001000000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

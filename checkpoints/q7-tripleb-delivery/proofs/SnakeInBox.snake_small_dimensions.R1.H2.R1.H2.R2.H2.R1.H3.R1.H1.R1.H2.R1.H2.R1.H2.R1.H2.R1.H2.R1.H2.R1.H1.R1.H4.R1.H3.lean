import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1298a2)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x103e00260)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c45782f) (leaf 0x63e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(finish h)⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf05d9256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x120890)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe3dc024e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x114621440)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x20238440861)) (.fork (leaf 0x1762bc558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x106e06262)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11f88e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x111e1c268)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x10ce12422)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcd593242)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1308b0)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x10c177) (leaf 0x11762726c)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb355f2bc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x87)) (.fork (leaf 0x1be27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd2d9e33a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda19426845)) (.fork (leaf 0x1762b45588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x110e1a268)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbc5712e0)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf25dd256)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2c45682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x133836)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcb58f240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xffdf825e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c678cb)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x115623444)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x6b056)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23a472869)) (.fork (leaf 0x11018f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc758730c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf23e2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdcdb2362)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcf597242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x118e2a26c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb255d2b8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x85)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x110619268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a472865)) (.fork (leaf 0x13623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2b45582d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10ae0e264)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xff5f725e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c124e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c668cb)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x114e22442)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb6565234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6704e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeddd4254)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd5da4246)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c64869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfc5f13e0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13583a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf55e3258)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10d613424)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xce595242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622b41882d)) (.fork (leaf 0x1722c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1025fd260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x117e2826c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4561234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123896)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11161b268)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744c821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c8a8)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x10c611266)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121812)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1005f93f0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1368bc)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb8569236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12b826)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x124898)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12f8ae)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x122894)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc838e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc738e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe95cb252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x103e003fe)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdf5b724c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13623445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb9d6c236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d418)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc9d8c240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x18628c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5d64234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd55a3246)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfbdf03de)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c436)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xf4de2258)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdc5b124a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10d613266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcdd94242)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x101dfc260)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x11762744c)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(prev h 29 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a804)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123816)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x105e04262)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe05b924c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c828)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x114a27)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12589a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2b45282d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x1338b6)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcbd9031e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf83ee)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb7d68236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6d05a)) (.fork (leaf 0x14227c4e899) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x124818)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12f82e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe2dbe37a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x113e2026a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12d8aa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15426845) (leaf 0x122814)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac738e3)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13783e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba15426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdfdb824c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1622bc568ab)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x110619430)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239462865)) (.fork (leaf 0x15623c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbbd702de)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2c45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e41a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb6d66234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x6a054)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd5da4346)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1358ba)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf5de4258)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdcdb224a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xced96242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd3f8)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728e3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4d62234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149862))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x106605262)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac578ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11161b434)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf3de0258)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x10ce12266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x121892)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x130830)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x116e2626c)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da39471865)) (.fork (leaf 0x1922a444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb8d6a236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12b8a6)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd7da8248)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe35bf37c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10f18d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bf))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x129822)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x11a62d26e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4c5824f7d9e262c0a7bdcf3315f53de678d8aa49eef3c6c5514f759e362a827b9cf1b153d3dc67938a829e433c845394f6f9e4229c2791cf2314c93c5e7918a629e5b29547968f17148d3db67968a429ed7242422b4f69921211527b3c90508793d9648180f69ec71f4448d4f6184fe1b8c48e4f5f92361ee44f487bc9ebb247c4708f5b8dea20f27acc91b0ede3d5e3ef87b69eab243c2ef89a90bb93d4e26286849ea3155c2ee4f4f8a5214ac4964f4d923a1b74427882e9e971b74427870a9e933bcc23c876908e53d1e60b8ef718313d160b5890e9e87225c48a4f4180ca017279fc81910363baa79ec2a11bd20aa279dc90d0b6e268c2da4f3994f629f479bc48100e2245a79ac49112313c4e57f8ef516013c3658e8b1f1e1f3c3c2b185651222044448f4f0f921e043408789110ace247a78ecb0d12ca2c3a78ccb3916763c5609c8145121a160c4874f1196563bf45964f1f8972027c4894f3195d62ba44ae8abe9e572b4c0548ad49e673ccc5728ad315aa3c947998f291e362b947958a95154a2adc7998f1b1e4e2b947958ae715962b3455f8ab315463cc45494f259552256c5554f2b95aa2b4c545895115193cce7998f2b1e362a9c7948a991e4a2a247908a791e3e3c4478a8f191e3a3c3c7868dbf1b7a2822786cf0d142d3c3e7878a249e3b3c745174f199e3228f278acf1514993c467888a5c9e3f3c7c5354f2b9e363ca47938f211e462aec55e8aa915562a9454a8a9715162a345428a7314ca3cac78b8f13148a291c5208a351cda28ca795ca55149e29440598f2a9e673c6c7948f27159e2b4455f8f2f156e2a9454b8f31950629ec4a58a7c9e5f2afc554895715553cb67968a311de228ca796cf1314693cae27e890a9e372a6c77d8a9c9e533c9c7928a869e4f3c9c7948f1b1e2e3c4c52b8a5914a229145238a41146a39ac5194f299e46299a793cf2114e93c967928f231e3e29a2792cf2114ed3c8e52f8ef914c13c865368ef314dd3c7e7888f1b14b53c4678a8f1114953c5678c8f1514753c6678e8f1914593c7678e8f1f1b7a36ec5034f1f9e1a285278ecf0f14453c6e7888f1714913c4678a8f1114713c5678c8f1514553c6678c8f1b1b7636e45024f1b9e1a284a78ccf0f14413c5e7888f13146d3c4678a8f1114513c5678a8f171b7236dc5014f179e1a284278acf0f143d3c4e7888a271e263c546da8db313fd3c567868a0c9e273c3c50d4f119e223c4c6db8db514013c4e7868a0e9e232874787c90714313c364818a0a9e1700244d0800a9e1300244cf800a9e0f00244ce800a9e0b00244cd800a9e0700244c8800a9e0300244c2800a9dff001449e80069dfb001449d80069df7001449c80069df3001449b80069def000449a80029deb000449980029de7000449880029de3000449780029ddf242448289289ddb241c48189269dd7241448489249dd3240c48389229dcf23fc0054ee591fa002a771c8f900153b8647a800a9dbf23cc0054edd915a002a76dc7f500153b663f9800a9daf1fc40054ed58e12001a769c707000d3b4638280069d9f1c0c0034ecd8e02001a765c6ff000d3b2637e80069d8f1bec0034ec58df2001a761c6d100053b0636780029d7f1b340014ebd8d96000a75dc6c900153ae6363800a9d6f1b140054eb58aee001a759c575000d3ac62b980069d5f15c40034ead8ade001a755c56d000d3aa62b580069d4f15a40034ea58a76000a751c53900053a8629b80029d3f14d40014e9d8a66000a74dc53100053a6625180069d2f12840034e95893e001a749c49d000d3a4624d80069d1f12640034e8d892e001a745c495000d3a2623880029d0f11bc0014e8588da001a741c46b000d3a0623480069cff119c0034e7d88ca001a73dc463000d39e623080069cef117c0034e7588ba001a739c429000539c621380029cdf10940014e6d8846000a735c421000539a6003841f0009399e003841d00093996003841b0009398e00384190009398600384170009397e00384150009397600184130001396e001841100013966001840f0001395e001840d00013956001840b0001394e00184090001394620380089c9f0fd40044e4d87e60022725c3a90011392617880089c8f0bbc0044e4585da0022721c2950009390614980049c7f0a440024e3d851e001271dc28d000938e614580049c6f0a240024e35850e0012719c285000938c614180049c5f099c0004e2d84ca0002715c263000138a613080009c4f097c0004e2584ba0022711c1230009388609080049c3f047c0024e1d823a001270dc11b0009386608c80049c2f045c0024e15822a0012709c1130009384606e80009c1f036c0004e0d81b20002705c08b0009382604480049c0f021c0024e05810a0012701c0830009380604080049bff01fc0024dfd80fa00126fdc07b000937e602d80009bef01640004df580ae00026f9c055000137c602980009bdf01440024ded809e00126f5c04d000937a602580049bcf01240024de5808e00126f1c0450009378601580009bbf00a40004ddd804e00026edc025000137660028023000d375e0028021000d3756002801f000d374e002801d000d3746002801b000d373e0028019000d373600080170005372e00080150005372600080130005371e000801100053716000800f0005370e000800d0005) (ReplayFast.packedGroup 6 0x3dde7bb91351e723dc289ad12515253c6659c8f191226168c59d51339232245461a86f7186d44c60ff81d900da1f3c48b512f83da2442896c91b1ffa3bac38e87b6a25704040bc8172a253243c0be803f1f91449e49090271ffa22c2892ca8b1fe62a32891cae915d614bc2968eee9c27243c0b58e1302dd4486777911f9df63bb288ec6df0f11446e21a85b89d9724747658ec510514466448887f10e5445e43a89eb10dd445625384310855444e388888310e5444669d835b1a793a1648785d9221e3a14777510f921e42c475485d8a21b0aec1588eeca217243c35c855b2161442601b82bb0545430e48881032185441e0fb8910a20b21bc4e78876a2070f4c880d0f3123943fe1de8920a1fb2484470880d116143ee4868137071a057287cc803100a3baa87bc5b312193c5678a858d122543d63b5891aa1e723141eb8920a1e3242c28890cd21df147477750d783f607f41008eed055a435c49550eb85523cf448e832b0646390487550ed91821fe445d50eb9c3a3bb2874c693048a2432873ce331dd9439637a879aa1c7243409690e1921a03ac0bc8160a1bf07f407581dca1bb029434880391219436e7d68eed006a029286cc10903d9435e1c382af055143560cc805c9dc71c7c3928eeaa15342a4021890e9d770d541ab8eec9db33b6475d8ee31259434e04b80991dd1434618c83171dd1433e48b878513b61e1a866c90b0a223a3428650cb8f02245a864c3cf05fa0f0a863c82b1239402e48c879b20161e42862c7bd1235430e0fe81f4a18307b40f98e15217f07fc77650bd9a76214c69e50bb8f621ecc77750b98f82246a85bc86d216e42e417d886ca17321b4409891ea16f201c48e50b591061c5443750b383ae251c0ed500d81da4032858c5d5121d42be4898251215b04a47e650ab869e25a41a450a988a624527fec77d1ff9416620190590d22244a853c7131dd5429625587c2a07b35fc6c0903d1192245a851c65b0cae24b2850c5dd134a176a84fc7e512314276348867aa1371ebc3d48eeea1330f6c16150978f2a246284ac811101e3baa849cb75171542465df82031781423e4d38516a11b244c2be8682a1171e2448b500585fa4012804c6f5114a4022844c79b13621e6275fc9190dde3afc3cc505b92361f4c82d5087845a244a842c90f203a25a47e450839082277c422508192160944060507f8a8a14f283ec55d10793c166b58f051ad9417648d87d320b941ee4be822ca0f3242c12680c0a0173a4480550779226092c81150758e1e1efa839cd3b1a7a215442b8eeea02f1a44489824b202d41c6060890aa0df24643f18fcaa0db0bd448e4f358b0221ca7f9cff31e6a242a835cca7196d3c0e6818f031a0941a64508878a0af362c82b50678fee0eec1e8891ca0cb242c12880bea0c7263c1df50618c92244282fc2fd0771417648d870f2035416e25b870f0f7541662018913095215f47ff5037a06e365282bd0371b254156426884b12593f7e2bd855d1fbd410e17a9042a0a7210c48f4e9d9d863a72827d04f0a254146489822f12f6400a827c9a50a29413626984d90a25412e2528472a0931524777504787aa066c1de50458c1214f2821c92107d24012815c8eb2055410648d84b70f7940fe69d83591a7940f66bf83dd1b0140ee3a789a90e9940e63d5892ca06f363c7838d90a06b158441e5029a052242a819c91b0fa6406a818c91b0fa61c3c80d502f8c461884775502d9f8a22c2815c5610c7d407e3bb901ea05314344d9850ea04f187c30e8eeaa04b24643ef8798a047244c0d79002a043160443c501f8eea3baa80ec175121d406e48d84ab0fce1eea80cc5d5138e175a80bc9130d3e3f4280ace991ddd404e48685b1138e16ba74ece9d1dd5404646c88df1259403e3778746a01b0c9c4c58328a00b24840cd9004a0173b547775009922a1d244f18746a00f08bc4894fa59f4a245a802c3d1077d400e1158912a003246c3b787df0f813ffe357867c9ffb1dec7754ffb911216044508ff98e2221c27fbc71710e13fd607a854f12393fce03c8911092624627f8c91304a208d27f7c23512253fb648686910b163fa27f5c3bb12413fa64868439111216c27f3c91d06460cac70e83551dd93f96487810b07423d127dac29b1f693f8e3c88ec90f2d3f8648888e50c7d3f7e77a86110a8614f27eec10b06893f6e48880ff03ed3f662af8eea9faf244c11e81a304613f56487855d0ba93f4e77a85430b0e14f27e8c19504693f3e48c86f30f213f3611a8981045d3f2e3cc89e10f2d3f260b7890e9f8f22e44904fc5902a205c7754fc3922a1c9c44b87469f830c247dfc3e9076d3ef63ed87e112593eee1f588f112213ede3ce8fb69f731f343e2892c9f4b3e943c28fb78f423bba7dac2991dd13ece48883e91f6301dc0f64faf921e177c4e185d89f5b030c0628eec9f57235c46383be9f531d7c3b18eea9f4f24440fb896b03e53e9648b87811d9a1e127d1c55b0aba24441f4891e9f430afc15e8ee89eaf246c3ae8f569f3f1d743de4f9d9b6237027a3cf4718453e6e7a38c209f333d1c60f4f979e8e30727cacf4718353c467888b369f273c4459a4f919e222cca7c7cf1116613e367888b2e9e1b3c345944f8b9e1a2c9a7c4cf0d16493e1e7868b229f0b3c345904f139e262c2a7c1cf1316113e067898b069eff)) (q (ReplayFast.packedGroup 6 0x3dcc8928f391ede3c5c7b6913ea50f0c3c48f83030ffe24727b1cced19d63d8c67582e719d93d8e7b18916a50b24543f68918a1af07fc86b50e79dee0aa479e90e704d144567968ee31dd6112c88a50c1a182244286acef300ee4352941cef5027e041406f5281847603c40ed527f9dee1c7437886d2a4fb244c09b8f2aa4f73bcc031805c9ff322247fc51539186247446588c722a60caa88dc90d0bce446a93ccef3011e01dc02e52779de2445283fcef520fd403648e8357201943b68768920a013402448a52759de6412a826d04d121549ce14e8f59122949c67bd86c0a4df244c11e8fd09e973bfc7a54fc19f8224827a4c4cb0c163d226f5c90b1bd6378c060526d92361ee44dd87c0a4d7244c843896f046149a6486815d12c2057a933c921078226041dd4fe39fc624627efc8171fbd40ee81d8914a4cb3bec04652638bb2243a930c5df121d497e1df8920a4bb0edc490525b8782248292cc345123d495e3238910a4ab190c48852538c8a2442928c6411221493e2ed890ea49b1774487524b8b722432924c2c3122d491e77b86d2a48b20b448e5243907e247a920c847123d48fe420891ea47b3bfc385523b907a247a91cc845123d48de3a389149e133c2420252358cfe244a919c67b122548c63c38916a45f1e6448c522d8f262462915c79b123148a63c18916a44f3bdc13452258e9e2452911c74d122948863a48914a43f1d2c48a521d8f82246a90dc7b9123548663dd891aa42f0c8c48e52159dea037a909c2c1122d48461628916a41f0b1c48b520d8596245a905c2c9122d482677e8578a40f3bcc02e52059de200b2901c171121d48063df891aa3ff3bfc14b51fd865624728fdc321123947e6193891ca3ef0c9448e51f5865224728f9c347123d47c61a6891ea3df0d2c48f51ed9dfa04928f5c16d121d47a60b1890ca3cf057448651e582b224328f1c15f121947860b0890ca3bf3bd429e51dd83e224428edc1f3122147660f78910a3af07d448851d58f6e246a8e9c82f12394746418891ca39f16d448651cd8b6e24328e5c5b112194726419891ca38f3c2447d51c58f2e24628e1c7911231470645a8920a37f22e44904f0b9e1624028dec8b1124146ee3408912a37320a448e51b7917624828dac8b7124146ce4598920a36302ec48551af877224828d6c231122546ae11989129f9b3f3448951a98a26242a7e5cfcb1231469e7798472a34b145c48551a38a1a242a8d0c5151215467e34189129e4b144448551438cfa244a8c1c67912253e067c0918315e63cc45748aeb15ea148c4858ad515b22b0c8a18aa91e3e2aaa790caa91556132448d5183a3063c8456a8ad31e4a3c845699183233e450c5628aad1ee6449479c8f6f1e2e44fc7b68a3f12822902792cabf15863c948a1519f95520254555519d832a466e1268236a333332c84d8ccca32f244c33d89cd0cfd46560ad890ca327246c3e784b71ebd464648d87b713ca43128c7c90f01fe05e480e518d96de17ac5b8518b86023ba27a8c90f0bc63d428c4c899230f21d44f3886ca27f44fc5294f219e422b7281ed03d1b09461681e8d82a3073c8456f4f399e7229fa892d125151d460644788749bdf00dc6f782a2a2ff07644b381dca2fb358444d8d62a2f703bc71181daa2f32efc32a8bc0a2ef332c3d18ccca2eb2efc32c8bc0a13f3dec84f850b017945ce03b891922e31f8c4854ebd92361ee475e90caa2df0a8471c82a2a2db17c40c98eef22d73bfc776516997fa3dec5fd5167979a2f3c5df8bc11766260c5d5516599121d5464551638c7e24428b0c6af0cf1457e2628678a2bb245445383a3123d456e085834ca2b30aa449f82a4a2af383c7068f44a2ab09ec161515384f6245a854d0a908a2242a8a8c885222d453e0b9890ea29b247413d83db06453efe7df8920a297247413b8355064d452648e827b079e0c8a8a3c91103f607d28a2c913026e08ec1194fe19222123c7f04f2d8b0e163c7754f7b9ef63cb412c86b3121d3cb635b890a9ef7244c127825512221afc4854f2b922608fc8434f2f837206dc7744f1b891e1432794c90f0ac242c2793c137210d3cce16a87a3122d3dde2cf85a11dd53de648e82fd07120c8a789cef108553c362cd85931dd53fd60798ff512193c463b487651dd53c7648d87bb13de1eda8a0d1411e3a3c447868f8316363c4c7bc8f771e663c9c7948f1b15f62ba457e8aa91e5e3cac5558aeb099e29f2795ca83152e3cac5558aa915d62ba45458a8d014e13e44854f2b954a2a4c5518ab915963cac5704f779eee2acc7bd8f31158d3de67bd8f311ef22b2c5718f3315f93c7678c8b44a2832d645ab9141168e3c745a451419f062c5c7c58f931e473c645a14f839f063c8c7908ae322823de45664f2395f23c8456e8ad315aa2bdc575895f15d13c868a08ac9158e3cbc8a1cf75155d45067ba8f7715693dd67ba914122863c84791913f1e59450e79c8a80a2834494548513f922a44fc4858a4f08a2294289fca4f2152294289ecc091e02302a89dcc431dfe311289cc91b18a21cb46295103923633e484f8cf6a26f44dc881891d1aae22346ac5137921a355c1ce8d58a207355c1cc8d58a07b40f46c090f31afd40f648e903d1b02440c6bf503da07a24827b8cda11e12368a89acda91e1636aa7bccf7715723de48928f291529) (ReplayFast.packedGroup 6 0x39fc8e653799e5a21ba9bbcd231a66350a9bac6f5112e48929b9cf331dd94dc66b083a71ac54db69b68912a6df0d44495536d847e42ba9b5c6511ddd4da64448581113221c29b3c57b0afe3baa9b2cb9d17654d8e23c91a6a013113c80450159232242c24791c51fc640548d453618ca2121c929535d92161fac9ae535f92323edc77786e924554d76485848f089e468a9adc475234d4d668638eb123914d5e48885550c9e495a9aad1a5135e3c929a9c90b0a3612148d453519242068c9a7c3d5235d4d3624591a6a69711fc34c84eea69324442b0848f11d6458a9a3c691267544061ef91009ec33d8413e8916a68b1f243ea9054a2bb457491b53438db649fa9a0c38d00720a8299fc55924ad4cf644e8f0aa67715f434250f3879e43ca99cc90d23ce258c8f45337921a45bc97891e6a66b460c4e49234a667120c28d8518a66324341c680f1266204ec8ca5331921a0e34078827126564652997c4331e254cb62ca85911dd54cae0998ee8a107420c48f5329849608da742d237243e3b1c74253278b121614775532585f20bdc7745323903a248418a8813123d4c86072810724294c7e072812724293a5e2cb88a110d93a3e7478e97235141fe2c2907ea5b3245c37092d8a63b474476790c6a6371fec3fe8eeaa6331a2c2c58684a62f050c096890d0d163c548cf530b8ff64c2a98ac84f10a23bba989c143025a243478a909ca50f4a1c1798309123a230c8d953119ef6092c91a530f921a05f401b9268a1e743cc8d9530d8b16221443c530b8db249fa8c5c2ff23154c2648e80f1072e09ec8a6899323f54c1e1379226a60b03b48f0530392420f540d490fea603245c1ea80672491411e8238920a5ff48cc34281af25fb1aac48852fba4ba4be60da81b31dd14bde7bd824b23054bd60829214a5e70c4c1888ee8a3cb24341cb80f123ca25b48ca52f182f205f477652ef80de4922976c27b072e0a82975c3cf078542ae855891ea1e743cc1ee891ca3c7243401b817d23c545462c59150a5d3243412180e523294b9e017814724094b9625e91a6a5c720244058eeaa5c3202496fc6ef248d4b7639591d4a5b71f441738916a5b3245c3e590caa5af244c2be868b23754b564898595099a460a7b6cd3f1ed94b4e68f8d2e9e73344c6778f38a5a3333c66f52cf995a3302966ccad19794b2e6468ca0a27344e463c52c998c631e289dcc6318fd44f689e913aa58f2f145ed503d978a2f82945d289175d4a4e5cc8bae9f2b2e645da4f7d9efa2e2a78ccf1916cd3e465a68b669f2f3c645b05169969a2d82899d13322d2323a899d139226631ea89cd1391f2e3e447ca8c2ca27344e46324f97a5223e5c9498bf2a5234a3c9488bdca51f4a349478bc6a51b4a249468bb0a5134a249458b9aa5133df49448b8c9efb3e147be8b769f0b3c647c28b629e833bcc6e48fa11e813c667c68f19169d448615d87590eb60ac4890516d8bda06348b650458b221ff477a855d0a8e4112825c77708ea3bcc309848b20953dc6455845aa26f23dc22c4f7584b603e27c1cf831ee944967c18ad9224a44dc5784f8d9f063e347b88ada9e0b3c1481e52999e0a4a6294ad29525314b1669b8d48a58734e46a352c19a6e351a95fcd191a514af668c8d26a577339c78b52b99992336a95bccc719b54ad66648cd8a567331c66c52b1994e32e2957cc8519314ab66438c9aa5573dfc6374f4797ce3d1a954cbe91e8d4a9e5de8bd0a54b2eec5e852a3977a2f4a950cb93174945068a08b82a53f45045c04f7595b23e327c1cf831eea2ac27c1caad15893e766cc8f9c9f03365c7ce4f8b9b3236727c9cd971b394a7694e8b6a9e474a745b45141a53a45045b64f8f9f1e2d4294ed29d1e463e4c7c58f811f062c6294ecf8f16a94a6e7c78b529f3b366c7ce50379b1a40da81ecd7d20794a666bd903ca30b35e48c252979aee4612782cd551e094a566a98f04a27f354489f51039a9e44fa7b6cd4d1ed93c5e67a8f169edf33cc7b74f0399e23c0c8818cfc9e073c0c684516998ee44ce89c8c609eff30cc7bf4f8798623e1a7c4cc2f1f1144ee6158f90a2733e5489c913b185244cc61c513ba276311a89cd13918a93d1e5fc8f469f372fdc7cd4f9997ea3e6289ecbf11f2d3e569498f95227a2fbc8b48bfea27b44f4606529397b24a465e1928f975a4a365cb928b97124a265b98f7d96be3e1678c8b4a9f1b2bbc8924f19a26e3c647c68f8516222bb47be4f199e322cf289bcad71ee32ab45604f7394823dca89aca3f1ee53e767ce91351ee2369a89ad1351b5d3e767ce91371ee2369289bd1351b593c167828d69226e357a782cf051ae544fe89f8d67226e357289fcf051ae13db67b68d65226e356a7b6cf051add3c5e78b91031a013c5e7818d0c9edf3dbc8818cfe9edf3c0c6854f399e72440c67d4f399e06341a7bfcf7f1e7244cc6204f39a276313a7bfd13918b93e1e7c38f7f226630fa7bfd13b18993e1e89c8c5a9f133e247c3913318793e1e89d8c4a9f1344e462c4f919f223e248998c3a9f1344ec6244f91a272315a7a3cf471f2245a46034f91a27a30527cdcf9b1f2245a46024f91a27a304a7cccf991f2245a46014f91a27a30427cbcf971f2245a46004f91a27a303a7c7cf8f1f223e0458a8f889f1f3c645a05125a24a3e3c7c38f7f1625449678c8b3e9ee7))) (q (q (ReplayFast.packedGroup 6 0x52f67b086d9249152ee489860d0d16465a9f5c8990e2e4faaa5cc88910f13d764528f5ca96f1f7c87254b58afa3ffaa54d4a9122552ce01f94b184ae3d12a57c57d239952b635492d4a9571fe447088bca9531aa496b54a781fa04cc90a54a5a41e4834033826f1dd1528e63989151922324c8b28c5f25914d3625f934ca72f24849cb89190ede46d2a50cb6f16e206340c98eeca1df146c877549f84f60e241504e19a32a38648f3549d92163c944d691a0a937246c38794998fa6486270dc1d51c360762a4bc275055152562278f24a927390c7765491921a0e2448e854d111a472aa47c90d0a9a22148e5548d8e424aea82fc921079e417a854d0a91229522e48e83892299522613b91faa90f24340789303806204d48ca502d9242238c81654859242521418c930321a1521649083d524be496c0d38fa0a6073e84981528f8dee24527b6c29f131a0a9a79cc3d524914aee3f384c523a93ffe2628ffea4533bf477753f7922e4fdc9144f8f922612dc8cb5371a6e22d74487890d16924ed47c78b6516f13d8e7b192baa7db4fb47b18f38a2fb45f47b64f039ec63c0a94dd371253544f69c0913c9f134e047c4541da6e250749478be09f0f4e047c352aba7024aaa791d3711e45520e9b88f8e9e3350749b88f18a53b4dc494e5139a83a4dc49c09138a5174dc4a0e928aa51b4dc4a0e928ca26750749b89381226632827cbd41d26e23e5a948d371283a4a42a40d41d26e24a3c5ed4f7da6e250747be4f85a6e250747c24f8da6e250747c64f83a6e250747c15289a6e250749448bb4a5434a7c9505295a2fa4a52782d17d1e094a668be9298a27f45f489f5103a2fa440a95fd3ed257d4af69f692bc9edf3d8c7b74f179ec633a478b547fa7da3452a3ed3ed1a2d51ee25784b31dd551e6489824d24dd51de48d84bf0efa4752a3ac68d28b951ce8ca8de723c151c609e81411dd145868b08912a72f4e5c48c546f8216475aa36c4a70b363c4aa35c14b029a3ba2a34d0911799519e43d8881125951964858e63088643c287bc90d223610d42f390f6a8c719943318eeea8c3247c77793150dd6414aa2fc7211229517635785970d09516e1d081071e895166486924b21ef26f487b5457a3d625c480e51e5921a00e412191e4a8ab32248908c8aa8a7245422788a5246d51465df82131781513e44c891ea89b245c03783db2425512e490861911ca46f2a24c913047a49aaa23caeb0a462ba2a22cff50a9a0772a21c9130286510612591aaa87f2434218943d8d32472aa1dcd3b282634f2a1cc913049a024c8d65437a83a4dc47c290931efa46345ae5435a5b64802a19c7df0f854ece9d98918a86301a40ff81dca85703c4a15542f921e092ca16c10b229d4f0e1ed93c2a85700e41cb8164a853181c30689110362509e1258feea84b2dbc9da85fb1219508e81b929720ae506aa10d25113a2458aa0fc88926f145064298361123d50664418876a26b1f7c48d529fa6e24a7c89a8b5b1ee650648a051359e4645027b9d3b5168d4fb668793231a214dc65868ff5161d45f648a917d123e358c9b893eca83b50747b9843b226950764869135007a3dcaa0dcd9f1f3950667c7929ca82f12fc24491a6a82b46345a4541390c2217c7775411874e0e84438540f85be0ba4495540d82860514437530582f24c129b6c91301264db2a05c4c308923c4aa04c3a7074221daa03c4bf09863baa768ced11d8e48b27e9ceeb212a157c7e95361a6c22442a02c8011179500e7688ec7245550064509236a7ff24347758f2d0a8639fa736ce6d1cd6468a9fed1a91cee468a9fdc92111ca46d29fcc51f0a4224b29fbc9ab21154fd64858eef088a43c29f9c915121e22842278f0d1d094fc6485851b090646a29f7c3a1070949d62449274a7db228448753eb911240829f4c6f510914f9e489814304a241429f2c39912394f8e48a88a1089e48da9f0c2e70fb2245a9efc03124094f7672182db1dd940a6485848f2051406680c890ea7b70f141e153d98a4e149449653d784a2242a9eac90f0bc6155493053d3921e178c2aa8f54a7a3123c32553cf87d20f0a9bfc91304964dfa9e6c5e31ddd3a468e1937d24563a4477753cb923223949e4c48f23854f1e6a18d45207e34ac69853c585760a7a9e1c06f27514f065b7818916e14efe5df865d178144968c68b5d22d13cc61ca83d91e113e0e7c18f3122494ef603592f0a777319c63e53b996de17e45b853b79a76218469e53b596de06045b85375a6ea24529d9c7a1090a47129d8cd211a614ebe32f8eee9cf3243c79485611cf14eb65b785f116e14eae5ca8b9c9d67243c4888555249a3acc8305257921e24442aa92571d6649329d4c0f103a94e467969390a74f2efc32f8bc0a177332c85d8ccc9d57494c7559162a74b422c74a90caa7470e9c48753a1835606b4774539f833e0684774539d80ea49929cdcb6f0bda2dc29ccc03f23d54e5e47083ed123d4dee9bd8918a6df0d4c9b753958dea4e4e9158e9123854e4629f91de9cf339e492653878c9a4e1a9c7c44f12154cfe488864f267d4e3606880d71dd94e2e8ef8eeaa713242c12891b0a70f194c4965385998633529c1c05f240d4e066128f61184d4dfe0a19002a6fb245448c86e924563b44912537ba6f63edc8e25023849a408a9bdc9191362121c9af4e7fa396) (ReplayFast.packedGroup 6 0x221444c9020a547244c8438959235546de46091b6a6f322149bc52a7a54e4a8c5df8bc1176e2eac4c18ba8abab56241e79266aba71cac4374e9389e23a4c27755d1847a3dfe0d18236a36f24848d989d9236d509e4898143284d3e26ae19232a8fb242c5698f211f05491648e9055125a233c922558fab1e247278bcf1728f94af678b92bc9f333e647c44f239e462df295fd29d16fd51f6a3e92bea70351f46924f879f0e4e047bf8c70ab9f3e1c63655cd9f0e31aa7b7cce51edd572e78f84ad1215572648c88f107da24429d1c91511524e8aae3cf1f0992242aae2c2450d3e2432ae1cf1f098e242aa97d52f12355706307858b0d164bfaad0d0f92b4155263739548aa8f396caa355bf9cae394c3959528a6c739649b1539d9bae4e72a3ac4a928e93d6e7ad891ea5df245c1ed92eea72f0fa49cb5491871a5242a86d50d1235529e07094a6a91b523448d52bba576246a982d305121951967309464a857090ca15545b827e516a9a1c7fb268553ee1c48397073224342c59116a5c31dd497052e58c1611e49725321824e4c82973c29b25cd456e48f83e922b53d066e18f409fa739747e9534d8ee24d32914c759221a1d6c91451119a7634f488894faa99b0d94a665509aa12244aa2bd457121d3cc61718f30a66b4cd44894e33923e38cc7208346a6171d949855425a84a2dc27c8d29b1f2156f67bd86ab1f9956ee48d87cf09564312acdc91d0732566aadccf7b049a5086a108910ab6f1cac3948eeaab6b23848db55b391ca46d2725ce4b1255439648c91db1f4e247c47690e4ab63248486891aeab5f248420191aeab5b1bd448f55ab896e1aa430c9346a113422448c55a991c23f1aad3cce31edd569622790b0ab474c8c40691aeab433bac786855b0c065652acfcf3f2379567648e83912b370d448fe53fb92421d84463860727f5566684a881b123e0fa44905597921a10c4a4755958a8e477aac9c91104960414883546d889251b29f9c90f122a4f8c37793f2ab23179c927558791d6561c48f558fa3ee47f47fa839923954f3e0d793ceab1b068c11e81d8ab173f4c7755589860a0c1c774558791e2239493382f512415616979891e9fa7396472a86031fa53e7e48d87cf1f3d560e04d809d1dd1560687c91049ec73d8c95e557f85ba24aaabecc5f18cd55a648986a90e56165cab4554ba17a247a9f6d3ed2a9624aaabdcf851efa424c9da8b5aaab3556448c9177122d55e60728fa0aaef1f3c48b55759236550c7d08919122e1f8cab9c7cf218955c66fd8dfd03b155be38e87232abd55b63fb889726193c0e668947fa8fe3384781556b8d22553aab4d55f2305559e42c8d3caacb2dbc0c58b709c0f381470581d89c03380470381d8a79b179c9e655638b161a44aaf8684aac34b6c3e7891704f6484aaafc6170c2a3baaaaeceb51ddd556e6eb8dd51b9e42fc9ce555999960b6c666555795d62ba406494471215555648d954323aa1f8c48c555392361c843f391d4aaa323448e350e9922643a4aa7d14313ae48caaa6c7212a29552e64482b91915552698d86d5248d551e87c86d9248d4fb664582b519114b4696893ecaa8b246c8ea95438ee62462aa0c7291eed429e38c90a6a43f24543f3844f243d54fe26684cb212954f648986a10d1248d2a9dc90b0fce468aa9cc59f102221b2a9bc7e72a6b1f3c3e14fc3922a1bd47e151e9921a47a44a191e0aa67244c8c189b5237554c692989c124a954bea878eeb0e5247527adc8971eb554b625884750c0a469aa95c131026a3ba2a94c8992a4f3c3443653639f524d8aa92c90d08721a7c8e555239c7e3bb2a90c1d51c06076aa8fc911175245e4a8ecbb3179150f648684392879506e9558be3255e3e6c8358f87256631ac7b18c81257a32549608ca5252a32cc81b8cc32836335482b8ce3252e3dbc8819377a8fa4ddaa8dcd43220544ae895890eaa2b545448d54c3923612eca61500192363d644db9000aa3305f40b2551784ee4bc2a8ad21d136e47529cecfad273942fe0fe90beaa27496471b91f0aa23243c2f1855524993aae48893fd1d564052815d02b1221543e3b687711dd55436394876d2435469e3b8848d234d45d65df8bc122ea19844965505829a370c14d802f2a09542e01782a0a2cf2f3c8b38ba9176554268d589552005541e48d876f0fc64642827d04f121543b647090ecaa0b3ba48699204aa071134a80c57f29ff10c478954fda77e4e9c77754fb86ba24aaa7cc7cf24353ffe7ff8912a05b181c8165463977e518c5e054f7921a08fc8f354f5854a261c1515155a5b61f3c8aa8916a9e7063c0c8892aa9e3023c0488ee8a99b0d641b1891f1dda2154a6654ef85c224aa6f7d16f1bde3bb2a76d2db218953aea3e8d22a9d3243409994d4a9cf261c90754e588f63bbaa71c35f10a6247aa70c4cd09963baaa01d4032075534e48984cd29a5537e3ef91c2a9bb239445e54db922e48344a49210a9a7395c72994d31225458e3559162a9b3247c92089c3247d535e346847f09dd5356486838d29a1504ea098ef91dd952b6a568912a9a71a2c9939232a96752cc48754d180724652a67c03f1dd9533677c8eeea9971bcc92354c992363d643ef87232259477648891d7129e4772901c90f240625148a754c781ca531612181d4a9871f4c90d54c185ca4d02a5fc0e9242d)) (q (ReplayFast.packedGroup 6 0x5c065e58b9525254506b7e9140adff22142c5886ea9a358bc44294d112195bf6460806f122d5bee22790cd1d095be63f396f78e424862b7ac90f089e2284931503da07a4a72b77c90d00725bbab79d62f10dd5bc68548f44addf243407396ed872e4652b37c0e92cdd5bae441880110dd5ba648587e729295b9e72196e59c463bb298cc6ab0c024c626f6ce091bda548ab71c4892d915a0e8669682ad3b1b84b4e56e1872e0a7ab6fc9192dbe247c6c388ed1b115b7e6c395c91b115b7664e891b2a86327a8b3cbb922cd5b6e32a820b12215b66109820f1dd95b5e2ce812f121d5b565c296d3170d51a64888bab176e51a2b69c1a51226186c0ce8910ada33c9426e8f12ad432484b50925cad9f47f44b391f8ad9b09ecac48ddb05415b2ea758d32ad931c743918eeaad67399c731931510aa24741c496b2aa170b94a8556c791123cd2b62c91d109e4722b61c913049a560c8d656c1923a09ec7bc532b82764caab5fc58110e95af6963913cad73247413d96b8ad7710ec01e890cad730f3c8fe56b7896a1f4c38c9218ad6b09ec1545503896a1c8ca814ed3a17e3bb403681dc9d8f3b1c76994d8ad670f3c13d82fd23f95ac65df820717815abe1268137047e024c20182369d933b2476a94d8ad5b092c4894ecf9232425c4f8922cad3712dcb4d4f1f9dd6543c9234f8d9f1a3c865548aab1e423c7c4855663973e2eccb314ec59d8a3b3ca6c56ab9e2249b2b54d5cd19015a9e1e782fd20be25fc92d56a58e2a1c6c77556a381e25872b50c99521fd5a7e304860b1dd53e367c68f83288e2b52b4ec9170f96422ab4dc69122855a660a19328ad2f167c8ef5239a0a6278491c534992221ae49a44f27922608ec48981a31e4d452e48e82772296259c8fe532f889a12d4997569592261a348cb5693922618348cb5691991244346455489a53a2f245ef5229991248a464551e19c3e3bb27e8c91304763f42a39c56110914a06486823b123a03c4940947323c2548470f8ebb29123bb27ccc0e7242d38169248e0524194a7694e8f98a27b4a7489e4f9ba53a3e6a954d29d25513d1e94e8f46a2734a7489c5133a53a44cab47c91d079e0bd48fe5537895654dab46c2e5122d5a2e44b8876ad13244c1259002ad0f24647dd8f5aa77b4834907827527795a161e383cd2c195a0e48a87e71d095a0648981a3047a4a8a784c3cd1e1159fe489840324ad549e4509526a8374a745d192a7176e3d1c9d5941aa9bb1dbca6e567d84764ca2b3dc0f104764e7c03381d4acf324843b791bcacef12a43468684ac03397472c890f089e5802b3ac8052b2959ce48e80ef06ae47d29d5cbcd22ce45e49d55671900a4542b37c3db03a9450688088c303a9538ea7191411dd959b61cc881f2646485aac8c90f088e5642b35cfbb07d2490ab34c91911d61234b0552579226510c4aa937e9d67244475989b124ad599e5b785fd16e1443e487844f0d5e443ab32cc890eb6322ab31d0911791504e8a09412aabb39fcaae91cca6bb4d7435c890aacc31c8c2269236acbf247c91d89f52485597648d87cb0e1e42e2a54c60129513a2e48c87a11d1647129afd655239d4ece9d9935eacb7111c2f39262acb354449bd56579236395472984cd29915396a728916acab17942f48fbcaca73bfc7775651a79a153479d5413a9c6504a7e5c069014957b648c8fb72bda121c7e5564f923a3de41c48e1d9c3a47f27d2c48b23455396a728fa4aab701a4aad53f7922e1e749fb56279caa39642bd85450ab6589ab26c23b2a4141d648d87df20e9592e10081fb1255592648c891b122a1c8480056479226051483b563992361cacb1c56459e1e475ab21c59d0b02244c951823b1219590634386a3237558fe30886131dd558f67bd86a91fad53be17594eeac772304a0256399236130caf15637a7460d9c43a563592361c847ab563383fe01a4ac65631924257c48de562f87320e7448e8885121958b6487824b02863f928dbc921100246da94ecbed2b8a2faa95fd2bf253a58ac5b2529da53a2df2b15cb6f16e22d744bb8b5aa7474e8c48a9629912e247ab13d2e3271558968dc89f5218d588e88088c1241d5886254890aac3f165ca99561d80de090c0ea897903a54bf67bd823720a2065497e561b891e4ff2905ce311c6a482ab0cce431c7a482ab0bc281244d5856486868b291d3f7648f83e91fb9584e38b87f71132220c43c534f92423e849a75611a9e23d02802d0051241583e25e84c11dd558360bf817b1255582e48c91c313da48b2b04ceed217e01b4b03ce011c0e55c4932560590ee272c43656039e5e562490a502d96923e444868b7916f64ed45ad9168a0f7244c83d9006a9f3246c78894f8a047408c48953a19dee396c79793a1124240b44885601921e3c3485855e9921e113caf45329832a4ca2affcf7b0496494aafec4a90d0957ee489823d21a6421a81cc7a5207157e644c93cd0b021782afbc90d0bc615248e6528fa51e2462afac91f0ac2226491d55f380de0752af8c779123157be3b3891aa7ef1b7c9fb55ed92323edc77786ed2455578672b95e0abd73b8ca8155e9921e1ae479455e79a8244fa814c90b0fd640a2af2c1db129a07728dbc767236d578e48d876f0fc64752af0cf2d24ed577e21884f4abbb2efc1078bc0abb7245c905894d241957666f99154abaf) (q (ReplayFast.packedGroup 6 0x2454390970ab0231fdc48e580f91b6519aafac91f11d61bcc40795f4b01b122c827523d8dda1b7c91e570b922a1bd4b85580b922223ac24786b930131584a10541bab76246a9b8d3712e4140b68169720ae4b324cb92536fa6de506abaac5972ea9601ebfc8bc8b00b243c5ae93b522654f8e48a87e727c5580648786b92c01506ea0d97feb0072bac0658ae8a8331c5c4009418ab431cac39495a0b003203443657ffaffe2472bd9ce592f655ffe8fe896323ed5ff648d87c50fba4872bfdc251046d5e1657480cd2f095fe68bc8baaafef1fdc43a511f889a42528fdd1fb227941ce69d8d3d20e60d941b1911eac07026c04e958301ce580abfad52b210d5fce48f884f0dd64902a32d4651ddd5fc639097c6a2bf1aac8af57efa70234cabf6d6bb09dd3dae8548f6aaaf708e411b51fba0ae4b1abb8c6032ee147e68fc899523f55faebf58914accb322464596652af55fae78686f128a55fa6222949c9cfb39f427757e7921e2d749da928cafcb51f47c6936d157d5f8e5a4890d2fc3243c5ae93b52f715f7e48990d31e55528ea519724afbb31f4bdf57db849a3f42be1d7c710e258bcbe157d9ae0242445e457d792361f2c38b921aac03156cb0056ed921a00e4b7657d584963f42be9c2471fdd451e4888249228d5f465f18f9aa9c734eca718d3caf9f18043469234af9b3ddcaaf86ab2a655f2e17a8ebb2e395f265bc9720af8f21c44fb886ca19f11dc86757c586760cbcb6757c3923a0bd4b86516da2da2dc2be0c72112355efe6489724af7b00e4a7b57bb855a592abdcd16921255ede0d381a91dd15ed6396891aaf67246c25894f8a8f3244c0499478aef35de469e57b18ab221442a5864f24115ebe0eb896103b15eb68498b9eaf5759b443857a992162b4ca239288a0af424c9495185a30a415a965d2c924524b2abd3cc6918f95e966489725195d5e8e486823b025247a2bd0d7332f3f3bfca7e579d96de2dc4a508efb2e695e6ea439588ae032e7cb805799ada6066c0d189112f2f244cb0fc6a92c3d521e486823b290d5e5677f9122af0f53ac6ba9786a6074c0c4865793a53a2e7c5ef97019752547c5d99700af2332fc781578f97be4a72bc6d093173e2ecabc5c061240d5e2655f890b15a6511c94557879a66350c8819422af0b033c4955067a646203483357838fee5062bc0c2a912860a9abbfc91d07a203c41cb9589242d4a46948913caefb4c8c3fb977b923a0e5cb86577986c60d947765777921e1aa49e95775a9c258d2bb9c5e30a92473ab2dd65b121d5dc62af9594a5cf010404892e6aedf583c775844b1e2552e62c594b8a26f44dc21f576d923e156442b9242a1731f7c39090b8a33b024c11e919ca97f24741e894bea5cb122c97251618d5e45844e99142ae53242c48789152e52113c3f58fa4ae1b5c3448e576b8792497abb4d2c925955d9e04995c72aa6242a737ce6f21295d9630186051dd55c667719718adb72efcb6d8bc0aec71ac478557618e4221e2841c90b0fd6123c8d454b98e2252e2b9cd73921055d7e0d19232a3bf156c8ef575d921a160444295f6ad9f5b3c48e53b392321fac9d955eb9ca657aabadc9132d3e5a52bacc8db12595d5e48f855710ae48e2baac6a90d095d4e489858b24655d463fb930cae9f5b4c0d79232ae9b215491e574b847643a2b9ecb5b2e7a243a841d08327e139f673e84f2ae935b4c30c90870476244a931d263123d5d1e2c9855b2ce95c3e37a970eae7b3e5cb9e57459f6e11ec8675743889a3c4a96fc6d925bd5cee96094eb2e755ca6b948914ae83244c0ca9442ae7f220c3888878ae7b424ca0a96d4a7eb1fbc78557098eba5c22841ce631cce420a9f8d3f127e95cee6998d212bcf350c69895e728455ce67308e6521055b1648e86df2d895cde9fb94e4a1971b6486557358bda17c47775703ab8a1a44b815733977e5b645e051a5a1de519422189af23495cc6adb87e30f85420e48f93152482420c37585591ddd5ca67719728ae5f039490a526391d63d6a740ce771d02498ab96c55921055cae77d8eeeaa6f1c84a9b5729922a243c22787eb219a4fca9edc3e327b544e689c92caae4f1c5c2cd932eae37247cb8d8eea9c97392c48c52758c0a49d2abdc7591ddd3c8648d875d0fbe4802725c6f512321fac24788eb2c154a5e94b90569c8f0a841528e471c95506e1e283cb12555b7e3f19200ab771d743f195baadbb5b74b6f941aadab5b54790957aa86f5b547909436a5975b74965541d9e425b54a0e52b1adba4ac2835d6dd20d53c667908f18a2733c84b6a9138a5173c84b6a928aa51b3c84b6a928c9f2f3c847cb52919e425b5494854819e425b54a404f7d9e425b547be4f859e423e127c1cf211f05424eb6a9092a5135b547909288a5435b54950529fadaa4a7c5c98ba6a06f5b7c81b5057adbe415ab92d6dd19455c8eb6a8b90ae435b545c7571fadba3292b84c7212e115c7607883d10659423e84791a8ae3742542af923aae3324543f5844b246d496e8fe832f24b55c5e7878f5aae2b248492d897f235d5c4e48f855710a248e29b5c64f26d55c4648d87cf096e486ab87c8eb2be95c3607883d1242d5c2e3f593e2ae131f3c25b9432ae0f12dc3425133adaa5b747908c732265508eb6f929928455c168488ba8ae07243407591e91c3e076a780cf011255) (ReplayFast.packedGroup 6 0xc24bb558d99222095cc635321834e4c82c6bd12531ab3dccbe458d3830a515ac68d25124aa275c4885567aace34eac67cff3035249eac66d5b70f85581e0349606b1971c84ab658c99c7642fac63c91107d2042c897546f92220fa4a3758c58d165a7c91952018f96429c90058c3973a5476a8e978ea24b3e44be491252e4163063558f1aaba3100c04995d0b17b07f4c5e58bf827e3ba2c5ec0ef216557460a182512ba162ee306868b316d62e68da89fd236562de91989b923753e261148f88b16b1a34c59c4b724653dae5e48f9aadb31974b2996d8b037606c48e50c7a64621b2829d241138a414a74dce9b218d458e48888eb22c544de89b8f6ab16339842a58f80b15f12a4b8058ad9eee201473690f8b12f3e34c4b4e6d92161aac73658ab8eca1da4c54cf772fe15be6b7c891ab14f381c77658a591d61bd4b8d58a3992a5c7ac50cabf12162b4cbc4944730a75af48bc9852b137614c945989ab13f459462f589d9f06406c56a589ba2f25af2c4cc3971a35625e7c897c8af7b5ef448657abaf5621b2af7c4032bde2482c4ac6e10e795356486824329a94d5ead097c6ad074e9cb71d45122d9442e48a890f0d52242c262844f22165b8cb4150bb9cbe42eabcfd3ab2f3e4eb4be45727ae4e3c42bcfcbcd2f3e4d5ac49c48f23893e763548597311d3c2e3f088e90d763c2aa9dc3592d1d4e3e9c7953aa6af2f349d5945126ad40de81b8f9cb1231c5c4385097a38a277484b588f8d1a5c1a8aed0a922b96236797986ea33f244c34684b7233d622eae3809326b961ee0dc987aa0c32444354860120c15e16bc28aeaa01324543f59008a8a7245437a87eb28a55fe681e97f92839622622790ccb10f1abc2c8932d2c1e3e927b7ccd11edd62160d1986f812661ba9dfd3bf22455a0e48a890f12161abc3f39682b10707940ef5881ab9e3202c3fce99209d61f66698f6ea4f306d493c50619222155432790609e533ca4487587b836e3ed29c5d32d2715608648981371e4e2564c104f29a65a3bac22686a91e5161e636c94ca9f0318049b586249f273e4c7c05877923e1584c2c4f8f922618343468f8eb0eb155c921519f92261804354919ea6af5284be456e392165b8ca9d57fb834608ecac197faa34b242c48f97130fc648e48d2935326293a067408eeea0c341844d89356b0e73ad48dc551faa3e5e3a736c90b091e1fac736976eb0e3265c8d752df90064b7a9bbcd1b26ed61be11f81292ff561b67c19168b0d7121428c5869992a5c8ac33ccbb259951064898129288161961ea806f03b1618ebdf96bd22755dae1f0976ab0c3201430a85410aa25a5ac2fc6012ced6176485844f0d7240a2c2dc1293041597648d87df2cb9616648f88eb0dea597abeccb95173a3e54bec536fa6de2472c2bc90d04860744a6a585591d24fd2c29cb95251a5af4b829480b0a306d47d9561f8c02587a99ec8e926795eee48d87e3098a4312bbad775123548be3d0922eac97592c15997ba9f67244412b8fb2b09f12dc39587292eb561367328e5f29c945b68b68b6ea56354ac7e654139a76504c69e4f8791ca5012b9acb6f2e6a2dc29dec91705ca4ef2b3dcdcb1b8659eab08cdc91b965842bd9ce532f65589e72e861d2c4d552672b8e5b2a9154166e38dc52a094aa69548f869e8f3d1c7c352aba5524aaa7c5cf47255540de81b8f8a9f2740dc7c9571fae3e4ac289ed71f19695c8eb8f8cb29e473c8cb9152bfa57e5c8a7cdcbe51f355c865bd9720adbb4a7cb6e558faffe563aaead5d512414e8672b93a0a5ff5b4c97f50ddab8a4372be7d7cf1225457e8af8912ae035f3c4895161a2c2244abb9d77312194b7e3af92dea17342e448d55eb9caa57aab57c1af2d5d5a9eb538920a65f1c649975661acc22452af0ce532bc155a63949568aa8f395caa353639ca64d8a9cecdd527395dc63fe9770ae8f180cba3527588ea49d2addd5bb123548e691c891ead6f5adc48d5637ac5e58daa54d4a91225529e18694a6a8b7516c487507f8c2a1ff42af907e9ecb3fd47b24f69a1523da2c03d8072e01566672c8e552b315b9e70596e6a58f4b1c89e500ba01634ea8fcd1f91239402e69e883510ae402ac25c1eb203961264888617091a1aa4815561d87aa58728b1c55f22c5611e0319278a2c724442479162b08b247c42885532471610eae2823f2465435603390d4b083247c2af9262b07f5de46a153c5806e4f12bc5c0732f1560f63eb9550acfb04a4b3e56878256049c7745481a90244f28edd1db220e3c3cb43583b8d2a1a2482a5779aef234eac1cc72110d960de488819b0386475ac04c91111d61aa4c0458358c021a12c19d12f1bfa475abb1c8e72ec55c3eb87891eacc72f2481e5807b00e598abddd7bb217d4a7665d8cbea47b3edc98a923d1ddd5ca6487890b0d5e5ca28d2c90b1cc64692a0ed41d253960c648d87cb305f1f8c862582da62a4902c15c9110abe180c92a582987a256248d74f719ee21b0ac13c7df26e95c6648a86f52e31609625884b51dd5608e7388eeaaa9b246c3ef954cb043244c11d81a3235556e67868fcd091a56e2c0fc7f7123a0f3c7d095a2b03b3ad492153a987a24ea2c0dd5892e1960668498f94b02f1f7c3909514a58f4a2c84892c6a14b1c5c3f190a4b02b246c3f1940721895cc63e784ab2e61604ebda8e46ae17))))) (q (q (q (ReplayFast.packedGroup 6 0x4b963b192e4a6e74dcc6655125a24a40b2ccfce0700da539aadad5b5124166766e98dcf2941666e6ec8dd5294139b67368eeaa49f3c3c0b4924ea5d300e4974542f921e04a4a1759999ef61aac8975647ac8e60e29adc77d26b55cfe44b973eac83590448959979002657a8a6c91d01e20e5c8a65027a04e477accac3891e79476634895f6b30f661c48b58238ff256d2c91d92312416316489858b31893da6c628912a793246447593c89dfb3bf48cc573dae7a5ee27aad3cd1ea947868a78de323c15b1644296c4b17362e44905099922e09ec84c4f718e422452817c3170616248448f902f323d603e48f87f70e425be437a8897268a1f2443c980f2481579e48e8d1b2bcd49c69388f711ed150f64868f2d111250f274fce9f3045380e7018dfb23b1382e7058dff23b1664e13c97fea3db07f40bc91eca6e73334aac9372b3231e2c3c691a0abcf3484af3598f9fe648b2ca2c90b21de3bbc24291a0ae071a44b819944a0fb41f448f598d922e09d4a4b8e3f2bb5662e48b827b25dd662670390daabcf247c69590bd2bcd661e1379248a253243c1289128a87b150ca1e53918aa24e42cc2cf7b21523f22b0bc26d2c2d5c6648a88972e31660e1c694f4b15f62bc48951479222066c8a358b792261a34b4f98b6b303382c6ff81f8b2ff225c3fb9604b2fb2034cb24de3a29e378c7a2597b923613143f38f1cb2f3225ca9f9838b2ef450c4e99182b27764ec4385975b1ba47ae4b691eab2e73c3c7a25971910a00e4486596fa346031c28c58d7b1ae40b2cb6c90d0d2215f487b55f7921a15f4afb596b9242512e3b795b313f2512a8e0c60d1186470293cc06524f15dbe48c87df11c21bd43b79392b29f12a4ca784312259653e48d994f2d921decbb756b587125ad2cb4c06d2f5d659e48d87712a99659644b87212c094f9644693e4b2c744044619714b2c3065409e80e925e9657e44191049bd704dc2cc8912af732d6c487890d168e4634bdc55f3847a0f540d195f29d63068c1ea8e1a9d6b3ad47588f3a9c27384c7e48deb1dd941f6408889920f965763d387ad125964de3fb9936b2b71b5ca6553bfb1364efcb5e54178c3e505acacc6f512313f1e490860711c63f1acabc91f114a597a8bec26b2c2d4b5e489860d25ad4b4e969917cb2ab4a24bc7595392321f7c844500f8fbe403aca8ccd328fd653e48d96c9257556b648a83a12b59593e48e827b2c9d52dea5b8918a183539c9248e3b1dda373c6ff90c0a4071f8c7e7564b83fa592a70ac90f1dda4bc470a9202ac9707fcb2582af056e3bb2c95c06d32565ebaca6c2432be5652e48792f11dda040490159498216095c0fc5947923652342cf85a11ff965169878eecb287380cc95538380e64e0a7cccf991239650670290eab27f245448c891b0ede5532a55c8c329554e769ce8205041224aaa55c76f29554e2e2ae938ab27b090c85f960701d642cac89d91312413fde7fb993b93f621bac9cc06d1c0e0b32c9bc89910e95aae48d95b72d5542b6489823f215941b69919605139e2264718906d123d63de487812931ed539e48b94e7242164ae48b8e0b29ce64aac6bd29b121e2d745b298d6b26b2e74a348bb92755526648d871729314ac6489823f256164ce7878561225d61de48f88a530ed64c66fd8dff242164be23f87cf09e564b648a87df0e421bd491b592b9c16380c908582f895660bac94d5c52da60854919592784f60b32c72d8e51235601e771976ea5133e3494d8b652f922e7c94498072125508e8819422b24b243c8a7951325e138c6442886ea78324841e882f5235d5976b2e891aaff34a34bfc548197565202a62c0632989481e6e18fa100ce481ac49c9190fc6624aa50cb6f16e25284486918d121e4f0471851b19fe6140c8d859238c3246f2c90d6d30c1a5ebac8fc9210ede43f2852c7d30ede4292c8ec92111c259e2c8dcf2d10f164660e481bd2545645e48d89190fa612dcaa19074ae0b24842019350a83b244c11e819528715f667af921d0e3a5382aa8c7cd2aa1424e7c6929b16ca5f248b490932fb22e54946941d2e0a40f280ad6d303464cd27ddc91912161f8c48589191f760fa4488848f20296456a35919cb06b1314c1a591387d23faac88c0ef06ae47dac87d8bd2c0d64363579346a98b03c4a62590b8eba2462c84c0e92165641e3e590a724d9387670e9216af175e2c774565d8eba5972bc5d7b729e25e2ac82cfe326d562ce34898b2a62712dc98958dd9ef663727ddcfbb1231640e71698bea40b024490258d381fe634ac6fd8df123560d63559834a633131498c59018d561864afe58ffa0d64acac7ec91b0eba464abafd6d32ebd63eebdb934ea02b4ff480a58f98806450ac7bd60d229d63d69788176b1e71a2c2a691cca403246c3ae87e3240163c63ae88cd0f3e5a72c77d3cd0bc163b62fd85e5240563ae9db9745287561e63fd9878b1d3179c8e75049891e2442b62c91d262a4744b629048a87f50fc775555daaba4742c73cee32ea1581e85f96071dd957f634895fcab67248430c95b29c6306147764e3d9c7a38c27d8c2571f614b8eb2b92e29c6338c48f950ed92421d8487658e58fce5b2478e58e3828646eac70c2571fc9637eb648f56a62f131430086ab262d62fe0a398be9c2f385c7109202b1bb3c3c2e68f44b1b708441068eecaed7) (ReplayFast.packedGroup 6 0x37746ed8f452c6e0a82992cddf123667d41128217123a664ca0d89172b8651d448787e329322434bc083d5264937ee2d0952e9bff1c8448a5991911e48e2b66c7e3121e5b34978914f203a24549d190a92a9a1c84cc89236ad9b506cb668dff1bfa0eac8eb4dff9bfe37ecadd89173262261c90756cda25e441c1d59942ab0b67fc48a5325921a49249068e051c7e4bc40e791e8a6ab4d5448553f591ce1ad444a93f49c5f565482299729bbf246c6ef8e2f33ea24741148221264a242c04d95832b0a0de499197b51dea377c49092f3123e3d0c43685a12a1e553448a5993b3262482ac2d4ab2b0a664a992d7b52b86506c3f195e3122e475449095430ee21db47bb988f0d4a1ad41ea93249beb4bcc6fa98c6a64b2474c38980f122967d6ae199f512324c944908305132a0c1cac1891b12161f8cb66932329f62452b66d6cd2f6a6834aaa95d924315b36ae199f512324c944908305060e246cac1890b28361f8ca4c96cd27c25be448a4fdb83fa3f6ab66c91704f62654b668df91be6492284cd95d19994c9648c95c3264a37e46f9809b1236242c3b787e32b76431496d9098a64b2464cfa891b0ede4c9448c891b0ede523448a5325921602749929589123e43f433a99f5264602748c589153423225cc1c59af8e4266babcdc90d072e2654b3d979ab41f162cafe5a0d9c5e377c77456ed921a03c4b765875923e61d42ab995723f9682e2cb9a09913221b2d03c7df2a895696ad2890eb3d72224cf55a058e6a1ccc8e55a01aa8a3c7482f8916b3eb67d448b83db3401530e48d87172985680eaab93b92f2a52829f7c38927dd680648d82290442245439099ff235e400448c59ff9236550caa68918a37f44041e791beb3fb647c48f52ed85ca00e497659fb92361dbcc1759f99f8a56d2cfbc475269967d648a891b2e122462cf9d5c911ca497aa8cc0372a31518e48d872132f53a063958f12a21f443c7404e8392161abc262938ea5f7572447092fb12414c4e0a1931312254276489858b213953de77692f1006653da866d0cd1e4a3a0c77751df8e2e5baa9b3d36723bd5b6eb6d96bca50f4a1c48f56dbadb6518acf8d7b52575579e69995e6afb34b6cbec53358806244c99a84c5123567be38e900ea5d34ba448658219226100cc1053df82760a6c9ef56a1ab922384b505463a2f2518c4888ef92d623bb27d7c90f0886179c7d7587590ae61d2cf6c91b0f966052cf5c71733c567a649095c911d6497c0d78910b3cf4afc791948325362d6cbf28b46b3cb247c47586f5248542ce0cd90b2b3c7162cc9d52039232123c4759202b3bf678479699df0e5664eacf0c80f0e5221dacefcf2d212a21d2ceec90b091e1f8c35584c523515cae9dc972b2941574e3bd877d1ffa3cb4ae959db8e42160445097aab3b31dbcada547790de51dc79f56ad8b023c542c5890f2d5a3fba829d053123d403e80789149e6b0e5cb178f351219675e77586ef1e3d6756b69860d1f7d674e87c930cb3272004cc957bd921a04a4bde57f3923e225cbf95097a12e2462ce8d1991df24dcace7d1e102023bb2803cf7b0d52401ace6c9191f6e1ba43ae9952b39712dc48d4e79ab9223948314eb39dde4dac32e81a330c940ae488890f2056121c47585611d6639e477793150dda2122ce4cfc53239671e0378eb0b327230c8df500da01a664ace2cf3f12413a6e7508e9a9e5f24847979870b3870e347da96d4b38312dc48d59bf82f203b40b259bdaf6a1c3ccddc38d007245bacdcc91d0a9a221498e59b792420f3c17a9912b36b3dec35c91d6a0d31c848344f2b922654ac7955077922651c483b5811ac5e64ec43c8389302166ce21791a388823c4a824c90b1ef6092c82491a2b36312d472a8e53299166be40699ad912e21b2cd4d6d3335166ae19f8f44ab6b2384ada89d52379619ea3f986719a566a61da91bcb34f5b4c30693c2b34b244ca0e897328f14b7e38f92deb0e32484c3890feb347247417a9993923a3bb475d9992b26f1604c9b4ea39d4648d2c88c90d264e472a7bfc23b1efd4236354908ca00b5724475900512213f56487844f114a3f52a16c90f074250b2b5dd6bb09e94f0e12193c2adab04b49f7573d9f1a5cf2a18c195047a50c2a1bd4372daa2432b39c91d2ce62624c8855c9ab92247c4768918ad8f42449d38910a513242c25587e3209d591e9bf96469e473c8c5b792bf29062d245a3897516e1476e48f891111de0fba7b3d6bb1ecd5c0e3469702b15b200cc5657f9aff2424a9c5ce5527155fee09497fa9f4f3e9c8ed57318eba5cc2813ce55204d601e7bb9806a72339649c84f7d9efa4a22caacf7d32a9641ec83891ab1d763ac48b57d9afb2246ac14d829124162c673498b0b10f621c4854f878ede3e1aa1ece5d28795c667299718a89f0bf499182f5289e5b1ac70d8e1121d481e0d49206ad7f2284b5f595b8ff6656ac17d82f123562eec5d8912b223644448e58d3b1a6243ac86c4a9321962cec598912aed75dac49058c1b182242ac5ad8b512253e763008f9caec7228cbb1585f8d56617ab0fd61f12256136733984cad3b5a7448b50639242418c92e51bf924246fc4f991b2aa6354c448859a1b2ee244a93cc2bf24f14e0e0479382a82f1df4a0b51b19ef646c2c78d8f1122d553eaa78912adb3197cb6c58478332611ac2ac6bd30a9)) (q (ReplayFast.packedGroup 6 0x46847f999989bbf377c48f4dfd909e21449f850cd922a242c7318445219a48827eac90b0fc6243c357891528a64e3c22787230e3a122cc438fd51dd565763ae995d122d3d2e48f86ed1d923b1c7a54de39222042c6f1946f318e37f4ce75585806e05f48f35055821642a48e88fe52f8d56d6ada89209e5f246c79782292b864154b688721122940beb17838d10e941563e7891732ba553448a595d8ede1dcc9a84f01999633341688f0132b960f634a983ca0eb246c3e99074a3031a449fa4e7b9cf648929a6c48f0fc63f8a9fac58b2e0d4cde777936b090e192a898d52d1eee623a6efc559123e21443fb923e9bb7619448b53d18d564f427dfc91b0e4255347ac87731f7d683649083e920c54136aaf9754a63f041498f522dab6e5a7ccfb51d9a3b22432cfdc1810bf22432d07cccb05a23332797cf2f12354d1648a87eb26e95bce99183692de53cbe79789210ede553448a4f2f9e5e0f549a29a0f33f6246c99195c3042e48b497983091de20274485904d341a4c0cb179117122948b679783d5268a683ccfd891b2646085c48f922d0ee21db47bb8ddb123648b43b687711eee3cbc1ea9345341e4c8c04e90d1342224526edc90b341a376c1b4930321a1376e48f9a11122948b6aa68914a68b570cb1a89149e5f570c48b9635122967ee48d99fb0e422452d07da0f0442085c6f9809b03aa683448559fb8b1667d448e888512364c8c4378309123e632c48a4e2b8d56558a8e9cdd91baa243407592f12f4537febd1817d12196836d06891ab22324344428431322168367089a0d1bfe027404d95831dee474c99192f321a2247c48a99671bf1474e490876f2a9a24526ffcdff12421dbcaa689149bf33ddcd085265922e381c036994324c968363f195c3293137feae18dff25b65be448a4dff922e683c1ea8ff51bfe4c8ccfa891d0452089411095c3042e68346e18dcb1de637e46f993011d620764a738f6104ea650c7768ef9234a474c7158ef91bf2372c6e187e3264667d448e82290442570ccfd8ef91bf2372c6e187e333ea247411495c31e5e1dbc9a24f2faa9a2452cfdd9fb1e5e43fc48f95c910a24c5484d9353090a19b491688372d2d38ae3f1952f2b6e58e49a296d0b41b683c7088dff33ea247411482250442570c10b9a0d1c563bc46ed8ddf33fe24526efc91707aa1f8c9918ddf1ec2245439099672df2578cceb98710b3e610448f8911112e632c8989811266d377e99182a106d258bc48a9967222e167ca974e2b9c22245c1ea932333ea2474ae18fa11dd243449798ef71c56661c48f95db1e6e377c9fa87e30ee2122c9a697bb0cda19d43ea87c92352147c83787ad230265726efcf77342224529a2cf2f123e4fd49a293150d4a4d4a8d2d62f110a4c3a826c7e30cde19d42cf952f2a1e122c9a6904d2f754606a339180ae53245c03783d5330d37fe6ff891b0ede553448a5997ad4a665a74bc7211d2d37fe6ff891f0452088449083130622560c485941b122e0f54c3899ff122937fe48d95c31bfe5ca44878597234a4c8c1849a1112295ca6490991f0c42532448a4dffa34a570c72c8ef31bfe4bcc04e9728a34b4694cb38914a34b246c48788990b2e4c8ccfa891d2b86469433686af323a242c04e809b1bbe434472e855d2716415443a51a5b3ea247448d890f0b2e4c8cae191a5013a026c6ef8e551cba3bd4ac1902f342224526ffc9210c46647a82ac8232471377e48d890f0b2e4c8c44c95b710da434449094c91229469648d8899234a15746ef5a0fa646570cd07866d0cea1834304860b124241546ff890f2b0a0c4c18895831bbd561648f9a0b2b6e246a8e8d0a92746174c7a24dff9bfe683c304891b2a1e553448a51c9a39226fc8e94dffa0aa683c30586090cea4c8c6ff821d0442683c300860d12423bc46fa91d09bff21b4adb891aa3a3247c44b8914ada348644f8921aa0ab683c30689210c16182433a866d2b860c6418b95831236242c3f190552b6e4754a8796d108962452c07c54d0b75415648d95b72431377e48d890b0fc654bcadb84492da24862943d323124264743b792869bbb543c8625a0f923667d448e9993341e377448f8ddf2646570c82a891f311e3ae448e93f5301e245282ac90b013a026c8689a111229377699182250442087418983090622560c485947530be243c4888df5021637747a28915274660e2d07c91b0b42167ca87954d1229377e48d8ddf0b3e16846fd89149bbf246c6ef890b264667d448e9993013a026c86892f3123e684448a4dfbaa1e553281ed28b212240f2bb8c59f2ee1377e48d95c30fc667dc6ef8dfb30bd377e48d87e333ea2474cc993232b86377cd07854d110a1a9435a905512361c8448a5055adfe4c3490c83090f921f5448f9055111e47426fdc59f1bf547468e888cf1259377eae1891b0fc651d448799f733ea2474cc98221043a377c04e809b1bea247c86893231e8637fca9c8dfb10d9377eae18ddf2b86246c3f19475121e2434488941b122e67dccfa891d33264c8c1128221043a3d8413a95852d9a3c3c085891f3322151cb8c952eb323247c9fa99f70fc62474b4b95b72a5e48642d087c90faa623c3529055332249126efcddf27c25be448a4ddfab86246c3f1949928ea67dccfa891d3326377c9918225043a4c94aaa95412b6e3bd4aca95751e1e) (q (ReplayFast.packedGroup 6 0x55ae48984b72ad5437e12190deb01b603448554d7896e535aafec6210d5e57f2ac8d65b1382564282ec90f1222247c1d08e36a1ab026c86a5627ab922384831522995d62ba4aab852d2451409e32e820312213b069d183a12f8d3cee48688851e755106be3944110d955ce9f096f8a3d747ac7a25017861221bad29c30934195f9613b8eecabcf34ac96095e6ad171c84b4550d992220fa486c50b381d642cabe0c2e52e51694648a96f716921a445a385ad0b4a6944be0891b34a25bdc5a495030fce12acbf28921288e694c55f8b470b4e2dc4be48f8d25363c6456990170b561694ab989171d821394a0b912d1cba409a760c7e7095655cc48b950320363d7c76090271ff95f06d20929b1f063e345698abf09c2135cbe09a4b12315f0648899a511425f044385027a04e589ca20d3232299405e5a4869112262d1c09486990b5a1694ae28911202e0654a2095cb016a246c82e87e7342e55cc48b8fdb27c2246c7af876f12313f6e1fd8401071a094448881951fb604a479e80e52b264bd4a8c8ed32c960ddca4b4f3d871a026c0ca95831f6a09bc1508f3d2f02055c86b95e4b4a713b426b96f8b4a3635c7c68abf09da135cb7c57e5adee2d243488b472fca5bdc5a48b470b4e2dc4be486910b5a1694a239a5109da135cb7c5a51957e3e3494d8f1915a66084d0b891aafcb243cbf298d6b49f0314d26c0330149692e22786b9343149ee9cf927ab49304a47f85a479002445a7e5c0c31f95502e2cd872b28154cce35c9332adef5bdc48c5a45a9e202929f1c13720f54cce22787e72665517ea2f93e2b4873e3455f82e500de3e0c5698093338e436ab7bc91b224a3e3455f84ed09ae1f8cb7b8914b483243c5ad918d344568fec9a97d0b47b51a49d58bb7233a2ea2af7d5ef23255fd611d97f4ad1351c4b445a3b8eba1dcc48b83d5346d68e6488891f061238dad1bd0ff13323faa6fcce571ca637e271cd3871c724cf2abdc2472af55a5e30a9696ac13373c6eb9608ae7b5cf49495585ab0a2432749ce9326293c7e3798f1e9dfb3bf49b95459921a10c4a2c5661922a1bd445296609c6f243c48f915b1fba38dc6f15099a132332aa6fc9190dea537a784c24107f20e6c7845301922e0afc980532186264c82d1ac92130e246bc48f932305fa66b2d19c3d105ea497a956d2ad18e63202a4ad495121568c648a844f114a164499689150fce1bc4b649236abd32294af451699f1a45a2d17c26f29813a1648a890f089e1ae43f3872126663a12d0cc48f0fd61462bf1c68d08fe2354c585793ada6260491a57cf896e5f3ab4ac4b72d296896d12819b12216896d1281a32f324dc4bc997e31f062b547c684a9157e5b4cd0c84ed09525be448a5a2d896e1f7ca4d5707adee5534cb384ed0eda3ddcb835a2badee246aa58c90f021652c2d14d1632a1d689e0d79234a32b06ec0de9194b44b068c48955358eba54d2d11cb652f916886c3b8918b43f5f440d18bd4a393472448e57938346066c5ea9792b43b3e0c2558ad4a16318b431990b0b41756dc84a9a0aa44f0a6491354d9a6460c24a6c54b5a96a244a99dc6a92675686e14d950a9c731ab49c3539791864e5c48f94ab123137b66f68fad1c72484acd1cdd71bb2374c48e83cf33454f3e17a93ceac4b589448e5761912e5d82921c91b29c23d6291fc91f247e27ec9215a1992261aac91a5a1791421c844385a158fbe1bbc8e15a138dca1b5478f4f218f9e3c8287ec7d52da1576645097f0b2631ae42479420a25f2edc5e656ddb0065e82a7dd4fb12295f0eacb8f0da1f238c26eec4dd0a31679e48d96d1218a1dc4adb54c39236572ca6189f1293157ae38b96d0a9f7244c48f94fb12420f5448c83131dea246c0d195cb11421c843ef99ff32ce56bca97859b2bd65f1c8a6890ca9f753ec48c595f8e2e657aa7dc913123e246ca7d8abf1f1a24841ea81a32b9634b4cf38d7517ae377404e809b2b063e849799267322656bc8d78cbb07ca0f844888ba907f23c343ef89149e1b352c77b8cdd12360f54a4c8f9f18be32ac137891518e6228439099671e165b4478692db0faa5f0cbe388711c0a24345a3891d1a3a59ccacd887f224a40fc78096912db9377648589212b96247c6ee8309225e24526eecddd33fe24526eed5cb12420f5448981a3123e644c488935d122944be45087212aa6659c85b8fbb8eda3c32a7dc92107aa244c04c8093014602844858919283653ec489891f013224841ea80971232024c485891b25e6068cae58ef51f76086c897890b12361f8c2478f1b251211242718ddca25f24441f48109322644bcaa18ff3326153ee7d0998721a564c6c1784e325113eee4898099012e248448c81b71dea246cae392f3012658dc831995d122257247dd99311c1e57cac98c90b0d7257241f4993112313eeeae389111226024c4aa950912163eec7bd848f269a398473285551d664942c98c7e3091e3c6ca1084490aaa543c7dd5637924206bcd064f1b92161ae478d4fbb92161ae47dd5129a252652aabacf2f12315656bc2928ab1df15f4c7755a591425692aa0c6a10d095caeb33972aa64b09bc9a052458f9e664623f84f6ae73225cb9c56cda62a2122b7ed1012dfa4922cd5c33d335555ce48d87672ae5673e48d8f1d0f9e1cac78890c4a8e72264a3959998e2e5e0a792c90b1e4a) (ReplayFast.packedGroup 6 0x18e434255b3ab662462c14cba930524eaaabbc91134e63e2c9558bd71bb62e8cabb892128fa246c390858b330e3e0c89298d7168e2284a2089173216464aa0bcba1254e3e2c95594173269578639295e0a82f2f5c6ed94171bb6246c5ea8bd7208251f45d48bb7179a2f04aee8f832536635cd3c86a91d0667043139346a083246c3908bd70b16376c5ea904112361c842c598292a2e3e0cc4e8ad309da4fd2a8bd29b224a635cd208b47342e5764836812927ca2474b869a652a2d41065d48bb7179a5144aee8f8325364494c6b9a41168e685caec906d02524f9448e95172e19505e48d8921282e2484c808ad4a82f3e0cad598d6b203246c3f384c5320216142c4912d1ffa505c2739040abbb5774a28891b0e422f5c5ea823d15aa2b4ca3184c50fce5be404989172a8a4b6c03783d534f6436aa3ed7b928f9605e7c1929ab30f246c390858b1222065456a8ad328c613143f396f9049a245caa292db00de0f5493c998b330e2474bf895d922a2632c9d1890f264651c471b55779232246c3909000b053162cb0098d71f3a246ab00cf8330be2b5293ac76f123160d6490891b0d1613143f398350b0a16248968ffd24e95ee60a1823d080655d49945a7d923669f448d95ab121d69f6490931912162b54d3e96af1f062e8cbdc9600a8fb6904d3e947d25354fee5d19600b4ef2e54a138f8b17ae69dca138f8b17ae162cd218195172a2454126964912424fec48d87213052089cabb89151236550cc0b8918aaef55dc48d998b3216605c48c5577923a632c44296ff2bb255dc48f9411264600fc08583e9229e456cc8995131c42071cca48eecb053246c0498195047a4ca40a098292a86553448c5829923612dc390984730522474c6596ff123e4c8c7df8918a7f7246c7ce890eb4ef242c98c891ab29301d4ca455778e42162cc6588852bb2247ca0894b0b02f605c48d5601973e459ab7ad47126514cee4009150a84f690c11e8b95122a69d4d348195284e4cec48d5427a84e5bd40499a6f2d5a580411e819501265ab448d87212aee246c390936d168e44947c19a1d313a2b54d3b92db0f9e67fcb949470aaef243cd2088a129064a6c5a3989d288255dab00c9210c0e5804d248b47224a3e0c56a93fb0e42246a9fdd3fb1232239482587eb2bc23cfca3b8885123a58c4cc556f5832a08f44858ad31f064a6c89298d734822d1c227824b02523fbc48d95c71e362462af0c44b2bc14fee9fd8918ac03243cd2088a129064a6c5a38f8315aa580435c96f50b5221c4771904b1231509e0ca823d334a242c5698f832536635cd20844f284e246cae38f1b123169f6ae896af34822d1ca41533ba2f24c6456a8f832536635c95f929f254e4a945d08bab1f3a2e527a9c6010d163d4cc6b99c126753d4e48d86010d163e0cd0e8ad50d563d4c3f385850b123ff493a912cb4872e544898bd51f1669d4d399a431f062b5435598aeb4872e54a5498d69bb724445d59091225d3c764888ba922f244baaaac0c300d60292a05c4eb28154fd60d18f8315aa1aacd0e823d27ea185430b95b72aaa3c740ff8ddaaaab3e0c56a823d1e3a555448b82e500de690c1ea9a7b84ea4922d3cd5d1121e2d6cd208b65121a5e7cb578ba9176d69dec23954323aa1f8c48c5a739756244494f9091254949de48d858b257e3c8c94d8b5d1f06687493b9a7315a93c7678e94f90a125782d3ad29f17464a9aa15d29f17464a9c955993528d22e5430c9287123166fe1cb99bea7572e8c5db93aaaa2f545ca155a73b21a38ac30a86170e525554a7c998b123a2214ac05a719f5a0292d37cbd734de3e2aafcc4432bf169be0499a69049a49ba93bcf8315aa11243959276b4db244c35598aeb4d73c8c5ca929f17424a9ad34cba912224a7c95292a722f22e545d05853ab6e21e271ec761123138ce7198e3d053d5e0e44b9782a51b4a34c294f5192361f4c25b96d0adc34434b7052079b92481a7aec55d1eb948c625b891ab2eb243c7bd8f0f32e93a2e74592309d2339ec748565b921e2294b2d8f511ddd5206b948ee8a98f01bc1ea81a7298d52fe18394beb0a7614ca40550b84f6542ad26c91725da1a4448654c59b96370cbdb94c4b29b653412180eb1dda3eb4d26516baaae600c8b59122a30b243c4528f28a5a74b4c8c25a67a20222bc90982db238969966eb8dcf047a42fc034819522fd698e4908fa126a16986a359508abd357a44875399921e06249cc505d921e092c0d7814320b962ee2c598baa733243c12b9398a42b038c07d83192429697e01d80392395694ed298920b4bb123c3f191c2aa83180434395409cf739ec91b5931b2622442d2dd3b5121d57c6af88920b4b324841e882f50336644a801d5c7096e400a9b3ceeb0a864d9ac9fc3d5327d4b263ae90b8b27f64fcd1b591588066452b92d72518e64b22d2bc06f1c355f06be08916b317245c172998ab4ab245cbe097b6ad1b5a34cc356778b2259daaf2c90b097e12249c750d7921a08ec87d4f1b92161f8c78d5781923a372c138977ea92f244c2c5956aa073248448c848720723b3cae488dd1f7a4224aa1875d21fe0f5448b51c191c2470277cd5931df24f72769c8c330e1564e84d89189e7b0b4c167960c9fb7244caaf915ea2bb40748ae914eb29704b46ec8dd51ba20e84ca551a3885a468ab97c3192e5d)))) (q (q (ReplayFast.packedGroup 6 0xe24b5a94f525b65fb2858c137047608dac68d7ad282a3e42c6ec40305fa0e12929d25331ba6342905cff50a9a24741e796c0ac574bc47768de524d15c8699182f530813e367c697c92e4258ac8b451eba3d6243ab0cd619241647cabcfcf3d25e1512e3ef8e90ad2757241f49240a46348c4b4956edb0325224bc79885a12247daa3fd47f33a23342a2ec90b15a6511c7cb5a79af923dcc7c14ffda0ae3dcc949522f9232121491751ff84ea3cf48ff594792224be4c6c51e5a2025a72814c91b214e3d4286cc1b321b15cd6aba8236a6673e84c9f58f3b1e62432c37d91128d140b649084032c6d64fe1f4819b327d68f68b49056a7f724643b894dea32b246c3ef877123a948268139208a3ef2ea482b51f5a3ea26248fb5493ad723874a4957e192222eac84892ad97663daaa8ecc5f30d25c8ca2a8c7d33365ac463397ad2a39500639094009f073e0cbe497212c5661b2ccfd81716ca5c84d208b4930d9625e4868b47231a625ad2dcf912f5a2d248c69a5b168d68fe9509a3eb4e73e54c8892a728d269ca717c7fd1c5d65de48b9183228665dcb6995c5333d3c66c0b8f18ae47325cb91513d992e44f2b8fcc972e3d573eae792acac03573c64155cdab9a4ab2b7bd5cd19053e6e5e58f9aaf1f2f2cbc74f239e462e8281ecf2317454a7e791929ea57f4afc5d05911a57e2e8a7cad2bf253d50dea1b8f94a52750dc9494f91a86e2e7a7c6cf8d1f214a6e7c6929a9f073e0c7c85055a0aa243ad09da131dd53a162558e849c6f38dc4884e539ca66442898c6012261378e6f1890ea9ef04a4a7b4f7d9efa40f2c71c14931c55a26b448912acef1824b3b59f9b3f224829b3d76526cd68eed1d8920afeb5fd448950cd9cc24332ce4d9c912414fbe17993ee9e53185c30a8f28b3af5b24ceb57f99efa5fe29c5ce5d27153d7640b8f5ca0bb41744885215827e4852d2eda5d12315646ac8890eae5f04ccb975a49b492244a87ed0fd12355fde44b97f6b047608c4904f219e42246ad0ac76d342958266ea9608af9f5f3c4895a33b46624829a6d34d12315bf646096fcb39b39a4ce659e991c267a2b9fc7f72e7d412612890489e6b0e2479a59d9b3b224829c8ce5d2721613ec278912b17762ec489508fa11e242aca5d94b121d68ded1b8920af03371cbc04f0985c63c2298fc197263d5b46b68891ab3534c8ccd457199caa5c62a1ece59287961e63af9878b4eb1f8ca8787c2b2b71c4c3b6995aa8671c3ca194fc78ff23f1a90fc9151142487ad1fd2a7347d4f8e11f93e2b4e75f447a35a3fb47e3d1a889c8a12225505e48a94171692520c95f9a73282e2d24a4192bf122a69d47c592ab17ae2f54b7b9417121a69d47c58bd5047e2f5c9558b49290600e448a96012fc204dc1c694d5232a073c9fd9a3d205a3e0c56a8ad3012661bc48d84a9266608dc5ad80b116ca0294be482e5275a4e6cb9a99cd122d68f6486838d007204dc8ca93fb0d522d24a4192bf174668f4485844f20522462bf0c915282e69d47c592ab17ae5f8448d8f9d121e4794ca3891cafc32454a0b9a751f164aacb008bd517ae2484bf08f9d12355bde5ca8ba1326a4dc48168f8315aa2b4cb7b84a91ffa69e4490861928b93ff62278ffd0b2e2284486823f310a089cb76944b123562162cb8b4929062434c428b5b16ca5e7c5db8ba921625d527fec9210c325172d39c91134e63e2c9558ffd28d22f545eb8b4929064afc4868ba326e240b47c18ad5095263945a49483257e2e8c9b8902d1f062b5435796f715a6243411f8039026e0e3487d94d530ae5abc8ce8e19038a073c490992120616396450859728ea2f5c305860931ca3b8ca2089169ffb2e545d08ddaa0630e347c18ad509522b4c049823f007240c4af786851236245c2ca859105ca3ff47e599f11bdd512eaec891ca7f72d24a4192bf121a243c9b8986f27f55f865a49483257e24344879371310a4fee9fd8ad31f065f82b00c90d17aa08fc5eb82272dda247448d9601121a2f5411f8bd7044e5bb448e891b08062484a258918ac0369a448d8601121a2d24a4192bf26e24fecbf08f832c02687456a866f0fce5c1c48c5a698b2e5762ca3c91b1692520c95f890d10023a5c9b893fb2fc23e0cb00994715a969d6a0b8b4929064afc94f890d122a69d4d3492a726e240b45d08f83172a2b4cc57990134de246c7c18ad50d7216745698093032a090cc809a492b4a18f422784ab0fce1c8428c84e3203562be5a49483257e69d48168f8315aa4dc435c929f254e2e84c578b94b2033e0c56a860128e9505ea0b92bf1e464a6c5ae8f8315aa6404a0b95fd1229640648986910afa1abc2549142abfb4afc94d8f8315a62b547918b5b16ba57f4c80990d12425744cc355fda57e4a6c7c18ad512363c8c5ae84ab15a62d6ca418b47025251e448896f909c6692c48c590db21a15f448d87e72bfa188cca75901a57e4a6c7c18ad315aa3c8c5ad99011242574493b5417922a4a7ca0b8915348655dc5ca94271f164aac5eb9829122a246cd3b87df123169de5ca9a43284e3e2c5eb9a77122a4aacd3e891b2f722484c1a890b24ea3d4c34595b32f72246c49086770b0a1624896952d123156ce48d97b92b66024c4908601047a440446188c7123a245c1c4827b05ca01bca1591531232484c70e88e52cf2390c86d84b734ce) (ReplayFast.packedGroup 6 0x4eacd334e77b406662c55f53cfa79e246a938d27123314f3e48c8915279e39c42cf950f2a994f3e48c93cf1cee6654a968915272e3d9c7bd98b51e5e3dfa7c3c8c31f0d4e5e48688850a9a4544b388803224939de9e79995123217447bd90a9122239dc9cb94e51ece245439099ff1dce4c8c48c87df0e423deca5588970dea37e4cd594d71cf6543cc1695c9208d3b9e48f90551ce2167ca87954c9d6f09ec1e78e04a9cb39dc9cb9323279e66544869151122939de25b93cf12321744346891708fe23543ae87cf27ee39dca72854b0c4a3adc77353978ba224449e7999512323dec48a8721272e3d9cc6b89190e421fdc6fc94d72a1e5532c6bc91f20aa39c42cf950f2a9959e6390858b3196415448f5397b3fe12dc346890d0b165d3c1ea9715272e0f0a9e7c91b279e2474cca89192cf24c8c17a891f122a1f7cb9092631bf21bd4a8798d6acf359e47b3891d072e4f3c9898919122a12dccff87df0e4254b448e8917079e09ecaa68f5934564f6c3b691af27c23ddcc94947d1c0a5614a495679923a6654486858b2cf24c8c17a891f34222452b3cc90d123224549edc4b70d1a5d4ccae954cb3c754b425b891d079e3f4cadb96d133c64554b1781cf22914f3e48d8919279e39c42cf950f2a9a24529e7c91d279e0bd448f9323332a684448a59a3922e0b940329700a79f24449e7891b2626245c48e839722920f3c13d97ff123217447bd90a9096e3d9ccd193db33fe24529edd0a90ba22464cca891d2626245c1cb91491ece4f6cc5a859f1ce2543c3468f7b096e59e41e7971511c220347e7890b226e05f4842901d2e2e2452cd1c91f0216668c1a99085122a47ac0bd92f1029e0544cff83a524b638147988e470ede690a9e7c91b0d1a4c4c48b890d0b16244448e83cf332a12dcba9974f279e24527e7c59f123239c4a87850509fe67dc7e78f76a26f247448b83cf04f642a428391372422524c70280751c12427ca7653db872e0f3c13d8f7b0cde3cbc0d78f09046e08e40a781531f924f6ccff8914a7b74e8c1e193db2b460f9cc09886cacf3162c0aa96792ea65d3c11b59c199960b64666597da772448a9e7c58b0e4267fcd1a93cf32f9491663398569d7312dc3e78e770d1a506c77391371d724912989d3131235680ebd69a031f214c4e48c97091229665648c99950806246cc5a8e710b3e543caa68914b32b6654989891ab32b665448d55e7ab4e32bca758cbf1e06579accac915332a243448c99672a9a1db47bb98b51e5e3dec7bf5995b32a2464c65891f061212dc84e995d2a99665648c89151236659caa699952a471db47bb5995896e5c2439098b50fbe67fcc3dc91d122e0f3c13d82fd071268ac7ac93e1340261ecca0579f922e09ec1e7947d1c0a5e7ab5ac91704f651f4b5a99951c0a548a93ad7ad24e95776bd69818a0830b54a5058d78c6a18dc8e15125921a4c9ca1f52718bee4262c16c91f272660b297dc91f0dea6164b2f92fb12213b9e48d875d096e464cadd8f9f1dce49c2a3dcad50a0e2b4a7bacf7507e15aee01c96baa46748cca9c947aabbf31ccbee58e7912e639a89bce6b226d615eb0098569df32f54c1a54cd874265d273ac89110fe21c28abd941242e0dc48ab8fb4b2fb65f448f519dab4e58048ce54d7912e54e27a9c7cf096e1a347a994d69cef39dc73a9990acd7516c7da51379cea44da7ccc3071f313d9e0978f66a8fb245c13d83cf24193d9e09498b4a26f44dc7b35701922e09ec1e79248a7130d041a191eaa3633fcc48591b127125c029d5d53f0fee48cc48c87df0e4227ec408880d264625fcad788712c5e58d4cf391d5122e4b6ca8793ab246624741e79715044e1a1448c86f52b925ae413d91491c3a3814924920d1e6e524ca3e8f0f2cd6215ca668ef91d9e3a34cc595dea8fb3fd47bd89190fbe03c4a818431246e243c92590a9031240729d5d14d1219699e1e79267340f681c48c5679b3ea571cba95071921601d40619070a3fb2474ac491fca5c31c34970542b9bf62462896d3232dae0dec43654958d5e5252ad9cb491f1963465ad890f333e3e5cc6851fb92222eac84891faa46348c4489547fa8fe34827a9c0c72489643e1e8990eb1874244c615275976660d68489488af732e54b765a7d9cae396ca4f82a1123a3d8498d94cab4ef24543788e7aa2c3244c26291609e7301bc79c4fb19f622442c14d5431235484690694db24223cdc9f0868d09dd64b644b992ca84f555ca5055778b3e21bad21d7b525b6486a9c5cf1d172a64d2b7bcc672ded664634699909cb3396472a931b27155dde2be9776a4ef45a482b96bd18e62454bb492292265653e6e292f92505661e48c87eb279150ce3e99432b21b31a489d55fda9425eb292ec91512361c7448a90011231512e48a944b12315c361c5970ca06b238c81a50f5a1ea1d9c92e55a5995e32c4bb48cab0f96317a8f9c91f23e6265c8f75a6f8216041c4888fa132d62462c80d29320ae555c8b64ed3a2023b4a8d6c9131fde25cc8d652e18dae4b826f5cf15029224346f5890eb15f2434096838d261d5c1e69d885d1a795996b328914a1f743ecb8f5a1d9f1a69045a459f1896e246aa20d18d206361b482b596983fe65a2ccfcb5b333d6486b959056a33b33546619857ae4643ee6398c7cb1cb38c448e57ed9226092c04b926ea9eb)) (q (ReplayFast.packedGroup 6 0x553285bd9a1216e092c8e852eb8d1a3ae448d84b71222689c91283e928f60bd4975891708fe1f3ccc890f51f56486c4858ebd1ce656dcc6c969f12323fcc9b152eba44a0bd43468eb9096e689c1f492eb33fe2452818c90d168e4ee48184de59bca246c3e784b71d7251eca7c860b2b6e5322a7cc91b1d7253e43908914a9935b4448c4de592323794488891b1d7244c43b6954d1229379648d8de5123a62ac25b8917244a3ae43469a2734a6245444b93aa9bcb678c48b89151bca5322cc8c91b28f6664280fc9210ff2407c8e0533fb03260d2b92d725195d6076754981cb0f704a409799a0a44b2464cf19224b23f06bc9425275975649d44885241923e1bd444b92411d5a3d6abf0cf911ee65eb2c0bd81730de515c9da8b471f225f82d13d6d3344d5b1648e87f72d89577e3a095dea44b489448f891b12421834c8f8918a9f3246cc478e71123612dca3d94f8a44b489448a891b096e58d448c52259d72246c912987b1222180448a8917123e24643ef86f511d654b499f93611cd63b0c7778721112e39ea761c91f2d66247c48c88eb0dea1f7c390889733ca414c7488ec31d3d39aec3d89110c023ae4c47891aa50b092c7978236b0f7246448d987b250a1dc43b68f76a50b2454aa68918b1571834a55587bb0f6246c25b8eb933413ec67878fb09bcb0bf41e799ff1f125c52c73c58b334161ee48c8f2f244a100c48a891b0fbe12dc48f8eb928f61c84cff996730f6639cb3e890ca95f24342e294aea44b246c48f92251d72246ca3d84b7123e42a448a88970e4237948c999cf332253e4c559285121639c4735891d33423d4ccfa90649bcb247c48a94c912314896490860d323e2462a64c917123612dccff8721112e3ae4a3d90a90fbe1bd4cb394c92a9a4eacb68952f0eda24749f08e71089a112c89883cf04f63adca3e99a1216e604448589111e5e699cb8a949304a2089c91282bb053e37946f3984b20f1664648d84b7339e1f3c27d850133223d2473596aaa8af5eb4bf050a78c1667daa3dc6090b3e623a75cceb90c12182c48d947b214e3d4448c547ba1523dec2e88eb92da6183430089111eae51ec49083e9021660cca2b946f1c3e24547f28147025a631c184945b0cd619a430586090d1a246cb6494911236244477b98bf22e654543b68918a9235a7c735844b2922242c7d989192cd6637c3ef96d1122e55148ab8fa11222042c2259459121606247d98eed2c2e3ba2a3dceb928f6182c3049029123151eea3d89151d7219ac305860931be2462a3dc915123232ec7ab8eb90cda18346ba89210c02244433586690c161824b69947b0ba23dec34690a912363374b6487df2da25514a8a93e12a1e3bc4735844b2922634c096918f22ae69e414c891f06fe225c1bc837532ea4bead3cc911025a463c9da981716ba2d94d3c97c32ad9634e75c86690d1a3d5c30489191236245430596c90fbe5454a878e6b2922112c3b6866b2da2183449095450ba2180448b89112da63dec854890d2416492cc698e5322ad55b668d891f217a31cc37a981717aa69ccc3797d118be5734655906b122e2eac4888b5d112e55b43fb937516924424c3693732f5a4acc5d98f631df2319cc2b8c7d1986430466a95e6a2af4f8448b8921123a0bf41e7827b20be3adc8aa947d2f865ae48ab8df106e20df47218df31c253b967729758af87245c1e796b4a2932eccc1a4f5792323ae430089111eae042c33586690c16182430696d30ba23dec34690a9123656dcb6887cf122e452476091eb2f8624328a4c911123a66dccff89149eaf245475c860b123e19a43048ee3112e21b4be39323327658bc306866b123a24847ab96d133fe245c9f09149039e5c02d16da2d1235539625984af21f144f6bdf913cab0b564c7674eb99d72678c48c5305ad225efacf1c91b0e2e3d4275cc9191d7224847c48914a01b3814806529f87023f927c4c91b0e424002ccada5927154f3e19c968e9d73245475c86ad0d421aac9e7999518be24642e88f7b0d1a42a448d8cdd2a9a659c25b87210fbe1dbc3b696d121fa3ddc9f087c91f1262d41118219044e0fe41ff929f123612dc39096d127c2659caa6876d1eee5c2448b99ff112e4eacc0890b7123a5ae4cf18eb728fa4c1472195851dd94a7e48f8d2d210a4a7c9d594e5272e41544488f0f1c7224b478388dd2c1a49547f991b11c8a420294fd0a90ba23dec8428d7512325c246558917096e67fc39086ad0d4245e46a58cbb16ba4a7ca3d981716ca69e481e92a7123a347417a903f34ce3adccdb979f07c22ea478e890d168e4aac73a986d1cee42645d98f6b2b9a41ac9598f632582508c6a18d3329d6569c66a8cc318e65aa4c34969103064fb275cd995123217447bd90a912223ae448a8f7f123e042ca724ee784ea3cf490654e5b2ce4eac9cb93a323d53dfe48a8eb9332a246444b93aaa1832444bdf8c8919165154b4882bb10a25a4c1ea819b00da43029d5c91b24675534cb3876d31513ae62e88919123a3ae448889152466246a75cc91f122a3ae4488891d05ea0fa434693ab12353ae6488868d12365534cb38eb9096e67fc3b7876d122e3ddcba799b6a75712dcb8487212ea6245c7ac9a66abbf322caef5233923a665448c9709122e0f3c39094d7096e67fc44b868d2a9a46547ac876d2a1e3ddc9198df9216e) (q (ReplayFast.packedGroup 6 0x246c3ef875d2b9224342a6868b110a39fcbf1937aa5c74b8c48d53998c5218ac8e154dd8c02246c7d090631da64b8e97194dca95f612c48f83a106120fa4085951322b666847ee890d123652bc48c891b122a1f7cc25890d0d16668409f93990c0241e4c715399b09666841c0890d1e2a247c18483a11fba1a2c9cc8fb32da6638c44299029f67050c4868f151f664b5c4429902a95f52bc2018e23295252cc0cd8257123e0fa408599812ab5388e0cd8e22a96752cc70b8eec9c47247c1d0830907d2042ca89915b04ae24348ee8e373066388c2be8eed007e05dc2f5888531e552be48c89150fbe4a3c12b83e9021624342a6868b25ce0e844428721295e52cc70b96791dda48dc77d8865266a24343458309036a06cc97c8fb51c5a4fbccb1955ca66b6604aad54af922a52bca0050798c7618e448f830907423f74947960b20f1640e2e098f2a733247c18483a107d2042ca89915b0336243478a825707d2042c1d091dd3066388c4428eed273263ca7d9c10b1f823eccc8159a192324f6448a891b1216131448c87212da2668448c891b1216131448a984b123e0c2499a8721025a65ec48b95e30742042c1f4902d2d564582cd0c91109c667728b0d513098a247c8b099a11ef61aac6f196d331694cd648693351222245448d890b098a2464ae09635122d5706c25891f07420c247ee928f121a4cd448d890b123e0c2448a84c528be5704c5d905d34a6639c1c09a38a66b246448d890b0fc6594c99a92eab4733decd1c588d88066232b55c91b098a1f8c2cf886b0b42543c8ea5079a5ce245c93c9480b097246448d98ab124224543ef984b121a00e483c89172d561fdc6f2872108064e5c7e18f49294e23accc188eb0c02245437a87df0d521584a5688a51092684c73d8851266d660eca5889706fe4dd4cc1912110a24742a53d2e7122a1c841728039025a1bd43ef891102160fa412b9279264a06ccc1994a71bce598481d950f1dd644349a18f6c9bcf24441f4810b04ae60ccc708de721523db488692229e933f0c48c891b30962434b55812d208a5dc47a44fc39232246c48a872112164aec7e189191236242c262984b121a04b4b5589150e4218248229163122a167cc9692f720a93f0eb8c950e9bcb246448d98ab12420c241c689150fbe5b546f28fc2ad5741e448b984b121a04b448c89150dea246c3ef98ab12425aac70f987711d669f47b88ddf122a246c3ef87232d92543c24691c29bbf377c48692e7007204b448a86f504ae49e49928105036645746e6928303025ec41bf945b26e9377e44b87f706e664b46ef97f31cf642a49298eeea8b74484cc15a7d92321f7c91296529c3f5aac83c891705ca612c486838d0072246448d8915315624844888e1f25ce4c940828f7134fa2454390891ab4fb4e5cd3e891104ae24340968919122a246c3ef966106e65bc4c965a7daa1e3bac1bf9a7c9c3f5aac48c89151236242c70f87211235387e95d97192a1d3dc648c89150dea246c3ef98ab124237947b88e2f912e48dab55d079122e612c4868919122a246cc5589211dea1ff4b5592e7264a610448856abb096243430489191216458c48d8915098a04b4b55859f06e664b497b90a91c5d5aae48c891b122a62ac4908de532593d2648a891131c242a4c965079922a246448d875d2325612e48d98cb1229379e1d0826f04ea62fc6f15481922e0b947d09480aca7242c26298c0ae632454433886b246e1bbc7bb5081921600fc06590809f333e6448e5619888a1474d0c52ad92222ea48bc92ac9be324441f4810b25f2631c71b8de325e637c4b0c522d8e5248b2972d2e523825cc28a4c27b343550ee94996629e9f1624a7f57078e422452ca7c319329d559eab397071e9e50ea99ac60126696486c9096bca66b1aac99a57e1b2f61c3c48d573b9e065cea992d27905ca3ed49928ee8b1ab4a6c5b298d51f2e5f848a452839dd243440709282b18b1ca4c6253b9a772599cb2950658b2e4582beed3ab2fb942d640190b49ea72bac2978ae89d87559cb83892c9cd71fdc8a853618b2e2284be351c18c12167cc5a54c99752244463989151ce65efc914989aa0672b54633903318bd53e601f9084a6c731cc48a98812c595a7e89082a8b1b3246c39097fc9ce731a463e94a2a273627c89c4ebd9cc25da290dcbc1204e2efa6eccdd91bae5a42730ce5f1cc259927d5ce671cd259929d5cdcf1ba25a42b16d869313e49129ecc9210c1a664a9decf3d27796356c6a8f8caca7594ca505a55922e069c7d09a54ac1b245cb06968525e201ac16b920ea87734ec69e9567287621749ec59c38612670aaa8c68f11025542c5dc91f267662ec184905ca3a315649f450b78e7e1d04be351bb8c021a2c2a691bb0c521892c13d827122961eebf08bb2a4a7244430084870ca2494a9fdc8eb091a4fea9cbc91b09964652988d3231002418a87ace712a1d51ee85493a30ba647aac7ad83331e9557648e890d0b1622142a699b92ab94bae48d92eb1d7251ec300988f1ce22454cc88918a5d7246c25b92eb21ea2462975d2eb123a1a3475c891b096e2444d139225021651ec48b89150e4267fc988860d0c166754d29939730f642dc738999112314c4691289110216246c25b8eb90d1a42a491a988f2622171c0a291d12c5a4eac48c50f5ac6a2452cc8c91b2a1e) (ReplayFast.packedGroup 6 0x2444485936d121a519c48e88850a9a246c88b8805100654b4a1f5387859e0b4c4955467922e612c485891304a2024ccc582bd057e51c411e8fcca8ff502471b4ebd9d7a4b329dbcd2d123e350c6a28d3b1a7a4edc698836128fd5a1668e968512394cf6356933cb3674e147b195a732f3347448e891f1a5a40fcba75927879e649ad08c58b342265e4cd99094b0972464c25891b2e122452782ccaf2d7634ec69e836525874adc7b18cbf254a569cb6592c52d764a5469e903710ae4a5cce892c2a78f1bbc92151538712454acc3c6f5330d5a16b4293c722064a5c78290369ee73dccd1154d1890e1944c15588fa52e40da7a1ccaf2d754ef694a93bca8f74a5c7c94f5799765aee95b8cbf1ec64a94bc352d3a06e44fc969548f8e421f7ccbc9544b097612ccff8914b097612ccc5891c9e333e0c7b98f18af0f4b04ad39786a77b4ef47c9551baa364a5aba7d4eb2f0d4ef688192969e0b3c1496294eb207e34aa961cf03220634849e3589f98e62454957989f2b994f2e37793caa7034e0496154eba9d64b0ab42d4eb1a694a966628cd6a56f330c95b4f959f2a4a92953cf95254d4a8695092a6a52b35d494a52999aea4a6294bcd75252d37c66f8891eb4cf699c490500da01a245acbbd97712253c7e78f8eeaac5758ac48658fbb1f62482a7bd4f712194996ab88e0124c9423684689129d6f3adc48b5a039f06680a7c3c6071f0d5c36b86891ca92b5254485535b89624d6a79ccf39122d5a6eb4d8912a06b40d448f56778d5e59dad1dc76f34753d3e2598f4ea38347044895065a0ca244abbbd777121d52fea5f891ca3eb47d448e50d9a1b2244290ac1a7242950de7c894369ebb3d7448f572f834e5cbad0ada151231673673199cc9f233e347c84e6f922a225cb028e6f246d5f2603190da9e333c64be4560dac1a245a95ad06b25695836b069685277949c68cc85f524e164b6c968914b097612ccf189189f9306047e453d9ad56457a892c92d1f7a1f1c90e584392161f8c7d2584b9236612cc219a6912296146488810b30a1610ec2185a11232246c2cf950f2a9a2452c21c91b30861c8448a5843b0965f1cc21984b12365f1c892891112324f6408583e9096e1a34b68974f09d6138c273948f2d763d5c48d8919096e5b4496d891102164e8c12b947b1e862454740988f238266427abc90b0fc63c947ab947b0496450ac21c91f112e2452c47c91107d2042c094824b035e38dc6f196f31c65449689285a10b3e2464cc88914a24b4494300891b3096246425b868d311e3d9caa098431eae1ab4a6887211229534648d952d21fa5b4427587c909ce3a0487c886f10f65344a3393871fea233c31251259236612c48689190b1622142a689150e42445cb38939710064492c25c91927b2612c48f891b262e0c24cd092e70742246448a87df0e424e5cb6a83fd07ee3f74b6a891b262e245448c8721272e1f7c975837f10d23ddc2cf85a133ae1db4bec93409fbb24447ee810b07d24a3ca8998e12e62651c77b8dcd264a245ca0097750b9e59d2c70c91f07420c24488810b07d2544c7ee928f04ae0e3409692e71bc66384a169925036a06cc97c90a902fe380c7058fb51c4e488c8ac939caceb1824b3a59479222095c1f4810b025a0e84ca392f900ea01dcc7a9283299d456615a9158a6833d849a05731a65a171c2e4900ea5d71804b6a8403316a246ab6ad84b123e246c98b812d071a245448c83090e424e5c3ef99a125ce0e84b6a829925d65cc4a57891b262e612c48f860133424b9c184838d2daa0a64c4698b4a95f24447ee825725f24a3ca008e36a62f24342c59317080652bc488890d2ad6246a98bc919122a4c5ca578911121a1534345984b123e66841d0858b110a63cc73f8ea912361c849cb86010b161f7c3ae96352aa2636496f9775099a59d4c3099d31e1e224444e98ed125a23749bd4ea9922e3aa417282bd2e513aa648d984b123e245448694af12221804cd08ea9230224342c58ef51236246439093970c0258543ef98b5123219c4218952e9d53245c48c86011f0e0c2497398faa62f0e04a57891112362454486868b1e2a153498b888534be39fc75488d5339a11fc7c04ea98532245c172826f06da0a8298bd31733424b9cbdb5317921a52bc09f99a125ce4c5c6e58ef7110a5204486868b1e2a153473f98f31232246c48a89110c022354ce68f8108fa3bbc75496752ee94c5e0a18bd5295e2d1ca41891112364c5c56a8f8332223c74be88c5f18e65aa448a94172b9a2434a548b5d30da04fc300984b123e0c24cd092e71a5a337448c98bf1de6638c787810102ce2dbcbd6951f18ce43ec63e9611028652bc488891b121a638c7878919122a1a2c3008f152ea659d496f94e0ac23245c65596111f4239e4a6e93631fe601cc65d8ed333460cd466192552d224b8c68d8d3b2572193cbdf8d751ec667446578cd5197e569cb9d58e3b17e3bcc09f99a1122a050ca578911121a1a2c30098e31e2a612c48f830925ce0e8448c91ef1de624544888601121a247c18492591de6246c48a87df0c021534345891f251e0ccca6e891711aa1d749cc862532a61dfc85c5259a4b25f8c48b8fa11da64b8c9a751efa3de47c494795c920f2246448d89150fbe244448688d50eba582c91591bb0efe42e283cc9171f423b4c971934eafc7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248489a99ff2f36165cbcb99ff123a0f6c48d84b71d2e4c8c8a69267121a1a44a81975512225664cc88918af2f5e5c4889a59123e246c74b98b32efa2432bcdc921123a245c489979b19562afc94d8b95257e68745eb9a3f326a5f44c4f906b122a2484489891b0e42245ccff890f1142352c48e827b07b631cc5ce8b5b231a3fec2c0950333b658148368c5f01e2499c5a391692dda4d8c6338c7d1232337448d890f122a228468e891d19562d6c55f954d32ce543c84a9599123e34b4488903f1d0a32ec56a94c91e855e6e486979b22993ad648a891f0dea1f7c486858111426574cf48e910aae61d491f962f1d695f16cff9a34a26b248448e8915121e0bf48a6890d31ba15f489a84033166246a89ac91d12420bf48a6890d0d22246c25b97531232248417e995d2a99637648e892105fa4534486827b071252fc48a890f1226100cb8281a31232698cc1490630536053448d95c9114263742c0913520a21c84be2937d1ef6247c9ca965aa4df49bc48a59519e066544aac92cb259949beb068918ac735b24a25560d92361dbcaa6540dadda52247cb97bdb0065ccaccccb952d7a5b74946568397522ecc48894892d065bb2d0ed29b3439646e442991aa9f305f4a7c5317922a246c48c931712421c8480054f984a253e2afed36330d2547c6ec95fc9beb3cb488b579f896a54d2adac9210ede2034ada538796de2dc4ab294a1030e4e1abefc31706325f7a8f3c39323cd4fc63f384ab27e16586ac49960ac371f8cb0d5937910a64da856c0931fe160c63ae98309ee73dcc7c657319a96440acd6c7213359480e48c876d240554de2559498a8cf1a9c35e892ca5bb130c96e4f938ede550ccdb547ba27e51eaa13d057284e3ff2a03d4072321546e68d93b0a8f74a64a3d53bd9a5a4b1448f93bd252a346ca8d8f92a62f4c5c48c9467122a246c3ae9536a7234e4477753179232519c48a87eb3096244c48b82e512361c8498b8911049606bcb3f9731121a04a411f80391e1242b4a8495c707fe55148ca979f123a37d4b8c889726ea4254a9799992d163bd4b1790d32f7a09bca06960c9beb612c4899731121a4c5c488824b035e2464a3389150fd6246c39090ad2b8e55147ac8099123e0fa4a378df5038e499aa06c2b5053d5cc6c258913262e24440d7967f122a246c390891928ce5cc4b8c889725d65032b98d3171222247c1f4984b122606bcb3f824b122a246c39089171232519cb98891d05ea4bacb1c89173096244cb98891d027a05047d0998aac734d04b02963934ce571c937540da12a5812b98d84b12264c5c48881af0496247cc638ff32cfe245448d8721122e2464a3387eb110a50fcb9888850e420504a0688051006501c8ca9114ae63542497597310b1e161c796950f21f21bbc9238ebf281251fc7b08de3075a0b541d894daae63247cc7293412f8d4c5e48a891b0e42245c48c94670fd6612c489848f30aa4c5cb8c86f5112e4dd4a29998711d664b49fd97312a1e39ec768876f0eda550c76790a9212a2434301855f26d65c6c76d93e90c9660acaff8ee11dba1a9c0d7810b336e24b48f5891d1102502298bd84b1226519c48c891512361c8497587eb262e571c04c80971fba112ca978ef529013f767ee891b12324c5ca3389150fd6571cb7c848f09c6468298bd317121a00e4c258913047e04a448d891705ca3f7448a891928ce56f40379324a223538c06a9110af3f2434bcf9338a62f4c5c48a99ff3316247298bd84b12264c5c20194671232245448d872125d659d4bb3876d1e5a57847865675a62e612c48984031236245448c94670e424bac3f59675328e612c11e8912b28f3f34ca38f0d0b0e543ca8a56758e42244c0a295e11e194c5e48f9317123a246c48b8fdd122a59d4b7296753096500493556e59232519c24782f51cf268543f5984b1226571c04c96e51dea5b547bd994727fa5d94a879904adcb1c847ac96e4a803612c11e8912aceb612c0d18912a62f4c5cc2589132cea026448d89191f0e247c48b809728ce123c48a940125e639e4d0a9765328e5b549a753179232245ca00891f3096244cb3a8099012e4bcc73c891b1f0e4c5cae39467091e3f7448a87eb285a60a47d08eab1ef65b52a16d84b1232245c48f891b1f0e59d44898099012e4bcc9a85675a802612ca245905b20a57faa00d84b0346244a992c0a50956148c8415855913a6152ca3c7eb0986112c82457319232661c7e9950eb1c33cb47865639ac723cfa9a0d3a3114238da7eed4671232506cc25891304a2024c7ee823d1f994bae48d84bf23293f7648b89153096244c7ee891b0e42100c9b6890d28ce051409e81411f42662ca40891d1de638c440288032229639699182f531c93f76c25891304a2024c7eb56d5922604f40db95089fef222438b8ff6b34324649fd889733bd5b961e795139f4261c2a33d467122a246448d875d2a99456e48f810b07d2456ca8996e4aafb39ccad296baa2cb51c4a8450fbb14643ec8b2957ca46f48dc74f965eaa3740fca8d5467a8ce612c48595d11225519ec259467121651e4485891728ce49e4c258913027a0504a40547f923e2214390943f28fd4c5e9799636a8cf612c485891304a2024ca33823d1f9950fe2c095d8a77b32ec48c8d2d197e4a94ad396cb258a4edc9de54679232612c4898145122a) (ReplayFast.packedGroup 6 0x5bb4cbe8e67277140c6bd08e672d8e598c5a38abf20625e6acbecb95157e2d1c7c68b9d121a50dccbe96eca84f509cb5e57e98a3a5fa2cc3d98712315e56bca8f96af432d1c55f9169172a3e345ce8bb3121a2b54849999d2cce4ee4bd08dd7284e598a849cabf22d22e547c68b9d1766424abdecad512162afc94d8b95257e64d489797bd1e325e5690d9794aaff2444085824b07d260cac0dd81b12253b16733972aa86f2e545a38f8d173a2434a1b8f851d8957e62b086b92bf15de665d89191a3a24749b99778a70f245c5b78b712aca4e1c0c3957f28f95c5648983d12e2a4354182996120ed3b16a449451172a5bb4a449685ad8e4ee2782cc6718fa34ac68e8f052f7e3d8c9d58e611dfa5a127ffc5971ffd54de48d87e32a6d5ef694d8b95257e64d489797bd1e31424e82b9092adbb1a442c5954e9f372e5456a8f83173a2ea45d98911157e4a6c95f993512163dac7cd96dd252547d65ca8ad51f062e745d9890b157e47d4a44978f1dfe5cccc019292b2c30274cb05819972a6062c0dc23b34913fde48d871729323fdca8a84b12f0f1db47965779a70a5de4bc3585bb0b6244ac0cd8193109658604d99612b0547d67c18b9d157e2ecca44978f24365e6a8bdc91308064f9aac4c23b123a03c41e881a32b125dfca9097e5afca2474077917b23e956eeadd8918acf724741cb83d104f659ecc0d509395aa242c55f96632dba424acccc91117564244ccc9662b07f4afc9534f059a56247c68e891d26c63c12b42cd1d123a4d8c633938518fa569cb4296cb1a424b147819295197e40dc65792972f7e440c9d5983e9d933b24762891f0dda3b1cba65901aa066402be2c7212f89410e8218920b3332d6cccc890eae7b2afcb9e545d957e5172984c91d07b64c22c48c59710fa224cc4853bf972a2afc8b49057277d50564878b9515aa24345d48b5b157e2d248b49415121668745ce8bb31222598cced93a71ea65b8ad18c91b0eba5532ba2d7451ddd5d56baa89151232246c3ae954cb203247cb8793fb2129676e4878b95169224345ad8abf22d2676cd0e8b9d1766598ca289900a217242c88595e53461505682b941533b55cf64858ad3288e5cf2accc91b096e3c82b16cc73122a5f44b54962d30d2522490d9454b10b3dacc428f9ab33324345a3918d347959967398caeab23243c45085812b21406648788a50ac24062940d60d12315f6ebed8912a6074c0c9cf9280adbb3d4cb6e5277957e45a45d48b9520ae2444639927724364e9cb329769277f4efc73199989f130af415f946aaeab5d5448a890f1f122284acc85972fe2246a7c4cf8912425d5448a890f28763e8c0cd891130ee24627d1cf892eaa50ec48f891b122a243c48c87df2cc267fc48c8921123e1bd448b83d5346e5724cab8fa3332150ee48b8f891242246c48a89192b3250ec48792d5122267fcc9f52d58fbe12dc35492d50fbe12dcab786170c2a4864a8a876d2a1e4cb4ba184e92a9d4b5696a9533232e1644a8791d5218a5b2427291a6aff315f4ab5543b9f122484acc8917034650ec48c890b095224842018915121e6174488891b34a63f5448f543bab32245c7c48921121e5d5448d84030346245448c8f2f28761f7c25b892103460f54c3b98710e425512a1dc91134a6093448f90b131962432cedcabf33b6415a7c4c9151f122462c80cb95157e68745ce8bb33202399473396c7287564065ca9a1d173a2ecc5ad9169121e45b4c8097f8a877448ca1d57f9aff25b74b3159dba7364a4cc808e6722455b8e5ca8b5b121e598cb7197f8ab332454acc891b0e425d5448789190fbe5454aec99671f7549c68cc92710a923ceaaccc915121e246cacc891f33b65d54acc891f217a243c48a8d2b157e245c655926f1236244c490929b172a4afcd0e8bd7347e64d4be8989f20d631cc5ce8b5b304224345a3918d22d25bb49b196c32b8a62cc8fd8e73123232ec65792b7197e4a9466e95a71e2e4b0448a891f0dea1f7c85e88a51a56248420183d50e425d7473d91991e065fbc6a1947b1a8234c46908d1b04f60bf475a56c39226248420181a3254605340a5934f062e5b0cd108910b3b7242c227992d123162ce48798771231566648b926f1226248420181a307aa61c4c1489152a9a24627bcd1fb2ed153f673997bf2d7a39847d594fcb073692c9e990eea67f600c7a98efca26b350c85e93b6a04322844008721110a4082b41d683226a4cfca0a9436a26722142c08874a27331cc48a913922655bee48789152df6242a937c9192c1a2452bcdd1232525552e81f954aaeab245c48a890f123a0f6cbaa89212f3649bc078914d2d824c8c74b891aa4df5e6c9378915121e24342be9839122a5d54bcd945f1242246c25b89190fbe1c84c6e58399142246ca8198391d4a664448c58dd923a245c13d8389297e0bf41ed96d12a8a4f84ca093011f69517ed168918af375d5448b979b121e517cc6e4ebd9d7a3bf2baac9152c1a2462bcbc91f1f8a40d648f88a5206949be48b891d07b62454487926f2b965e5c490975533ea465c348890d01e209ec8a68f7926463a5c48d5755af2e49bc48b890f2f36517e4908913034653ec48e83db122a0bf4ad7891912360af437a827b071252fcac1945f12155e5e48a891b0e42400448c5135b06a5a0a937c91d122e2454487827b24de)) (q (ReplayFast.packedGroup 6 0x5f946f98eed123e4c8c7f78277112e092c8fc995912220d8c82957e5923a03c41e895212fca5deac6ec91d01e20f4448d99e32a9a1f7c25b87212e121db43b8891731ba3ddc13d93092c525eaab8dd79b12425c6c0d189130d225b4c48d84b72ea55c6e48c891d2eaa2454bcd971b283e2ea47cf971512420f4417a96731a3a2afc94d8b95307e246c66e87df2f7a12ac24795bb293667fcaa996f9122e32acaf0872130aa659ca4b8c5f31ba561c3b687c90faa4c246fd90951c5644bc9558d4b19763cb45a38ea11d4a2f5c73a8f8d24aa5f448ba8b9d214657345d999d120d65224959924533655ef648a891b19ba2474baa979b2e36507c5d48f9f12420f4417a9673157e4a6c5ca983f2f7a1c849e09a3132ce5534a4b89171956550c3b6840307f20ffc98492671e5a352c5a383e11f364aa4d338d2d267e2f5c34899e3096e086462f92652b9a4e1c8358ff921262d74a81904c9ff35a4465d891d207e347463392452d7632bcbdf8c7318f94cfe48a979b12425c6cbaa891d1f3e242c48d8721278268c448b83d105ea525caa6954324ce659c3b68f2d34ce34b4a0f8ba92f7a2afc94d8b95307e4c245a38f9b2552100c6a58cab19762b5466e9673207e34748fa95cf20d64cfc48a97552f365c6c48e8f9f12424f04d188cab283e245c9848b471f362ea4bde8abf25362e54c1f92a923ea573c835891b0e420f4417a94972a9a550c93399670eda3cb4d3384031cea0f846a583ff07f232ec56a87df19ba5c5468e949b1ff23fec44496b7113a2d7474e8fe92a4a1a7434b84d124ca426457593872566626c7b18c69233a65e299fcc5f18ce491495b96bb1ec632bccbc95a7270a556499f99d12d224a4c90d9862b4cf247417a8897066e6044b5c53c1922a246cbcd971b123a4f04aa1954c9f3f244448c941fb4b2246caa1954cae2b2464b8a8915123612aca0f95e12aa61db4715541fae2a24543f5891b09565e6c490971b283e526c62f8abf25362e54c1f92bf1f3e245c9848b471f1a64d49558b9d123a0bd465d8cab19ba0f44b39903f2eaa34744898bd708060fe41ff97d10e426154cff90fd2df255cc6a595cd2c0a699cd2c87c91d6e41ac450889711220f845d49691270e2d746969175176645a4a449057248a31ccb5e957ca83f246c48a87eb123a5e6c9e087212a865452b8ac919122a68c448a891b2eaa5e6cb8d872119ba32ec490891d05ea0f4468e8abf25362e54c1f92bf122e32ac13d9309168e3e34c9a971533fe5534cb3949734b2499c3b6840307f20ffc5d48f9b07c23cb4a0f8d4b223221bcb029527255266b462f93e5110e566c44e8b5d2b9a5a3c780906b06aa4acc7b199792b4e4e1492290931d8a5e82b8ad9ff27815c6e48a971b34622462b8dd71b19ba246c48f891d2f3624841e88915122e32ac13d8721112e5c542c5981125862474bcd892107a2246cb8a891533fe1c842c59a35123e225cc088691096e245c13d975533ea100c10c95392c0a431cbd5926520ce5df47fa95c912321bd43ef996733225b44d0895e108624f848aa924b2bb63cdcc0e909aa5872f54961891b096e2484a2f89190fbe6372961cd4b33d654e4b0290c718be5df470e96b9168e2464cc895e1157e4a6c5ca92bf1bb660fcbe892a92b9a41ac65d8919175634ac48f979b122a5d5468e891d23ea49149615715923e245444b891b0e425e6c48e89132e2a1f9c25595e1285624842019a00a8575814408942aae2b2afc94d8b95257e5c6c6ed983f17ae5f449548913123e245444b891b0e42247448b827b19562eac4888cdd1a565e6c49083d12eaa347448599ff21aa5c542018d4b2c0a4c8c408977d168e246465d91f50fbe659c7fb8dfb2b9e677c62f8ef120d64f9492291fd1c3a4b0e95b92c31ec632bc488909117562e547c68b9d17665224633890b15aa528c89d96bd2526555cc019778ae375c6c48d891f122a578444b891927f6480cc52571b92362454390971b2eda566448c576d922a5e6c490891b123e5c6ccff8721112e12dcb6e891d07a2162cd1a84032c0a419cae490c7043254e4cfa98110d225d5448b926504f65ae448c93fb0dea1f7cb68999134225db49f091550862576c79b909ba926426c27a998f21015c6e48a971b1752640448d8721123e24649fd875d1e4223aca6f84b50c7a5f12c80d71b17522f5c489891f122a225c48d872115aa242c66e891d2f362484baa8abf25362e5495f8917195609eccff97150806352cb0288112efa246465d990133422d1c6fd8b5d11123e348b484b518be64d4d1f997d2da25f44ae7924527c241ac95b8eb718e63c12be2d09524c55c6e48a971b34622462b8dd7552f7a2afc94d8b95307e2f5cbe892a91226247c48a889712361c8466e891d2f3624841e88917195667fc48c8cbb27f61bd447587df2a9a1db4796971b2f8a3bc4b5b84b5080659ec62f96d11a962d1cae693e123ea41ac75b9245256e31cc7824ffd957e2b4ca2e8ffca25f247494d8b95257e64d48978f8d168e03c41cb823b02525462897c91d25362e5495f9935225e3e34a289733168e3aec1cb914aa453244cac193e6a9472b54bdf94a31bb248a47c29426b1b74eacc6d93ecaf372454b068918a79724643f587752795509e5ca891117564244a13597d957e50dcaab8b95157e2d1c7c68b9d121a) (q (ReplayFast.packedGroup 6 0xfa4c28890d2d0e246448d954d2a461c848e0950f2da63b04778946f306647ac979803f22b5504eb43891312321804a91c9131236659caa69523316944d6c39890d26124a7465f95a71e2e44d46658ccd2ab21ebca719413261e6264b5d5687ad0e2452a71d4e325824a5481b92972206350cb658d1b04f60e5cbe555638e521cac35484b72ac54a9648d8883254957ae48d87d32bd543561ea991321aa4bcad07c90d341e67049b98f0129e600dc8f35697900a156cb4b5687a6065a1c48c99592f36247c45099ff1f76244c9388597122264fcbf8891a9f77100c48d99672a9a3eecaec527192264b5448d568792326564b4391a312293e6e15f90d4a347246c4869303123e67fccb3954d0e421db47969129122224349819967123655343b68f2d346232ac39087df33fe3374bcd8885168e2afc94d8b95257e243c5ae8f73326a60fc1ea8d2d123e525c4c084031a9621c478698e5113a12d4af091a308625adc7899913197643f47cd8c5f175249c4954989f2bbe2afc5a38f8d172a2e745d99030abbf41ac63395df275d53fe25a94fea2530f540cd9913327e6392b43c9151236246498199592f36247ccff99672a9a1db4b438c731232246c981954d0eda68c4655872132ce6564cff8cdd121e4ed455f929b172a4afc5ae8f73326a2e741ea979b1a5a247c894837f08060dac1c0993f3042652cd168bd5292e5f349878ba9096e4cf47bb937318be68fcbe88b4915aa2eccb6890fd2a9e5aa4b16989f212668f493b93bf27c21f2434490fb30e640cc65896b51d8632ec65f929d30ce346c9668f6f2fde3d8c69092d1258a4edc69892991a824b4a894cc731232246c981954d0eda68c4655872132ce337448793b5157e4a6c5ca92bf16ba3dccc9a8b9d307e5e6c6968d4b22525b4c0cd81a3343e2ea44898bd5292e5f34954989f1766678c25b933d315250345a48ad520d6317c87e953d11224d8cd1e9277213261cc8198cb1259d44a66a58c731232246c981954d0eda1c843ef996734626564cff8cdd121e4ed41ea979b1a5a247cbdc83f907fe094411d94f9025249946ff96d129324f8462f97a3110a3cb4a088f0d225210c413a8f132bb642a479e9084ad0f243c99083d5122261440cd9913327e0c449799687008252c49d198a930994b3e94e92cf30f95e8e55f929b172a4afc4878b5d1ee664d4c1f92ab27c25e6ca718cab276a2e745a491d322d23bb4b489373303209d49578cbb2d52576c83598691e7a4acc9c297a32b4e03c4ba757b99a9631cc48d954d0eda68c4655872132ce337455f929b172a4afc4878b5d1ee664d45ce979b1a5a244c5ea94972f9a678c25b933d1eee62a4d1f97d116922b5462f96d121fa553c448989f22d2137c344906b2f722bac84c928d1ce632ec9d754e592265b74a729150af9b244c7bb87eb0d56123c25497cd22863954225980709b61462c26c9132b06606a819d4fd1ce631f481993bea19754b448b875d0f9e243434c847f11aa565c44290cb27ee43e4c2697651dd64ffc9c850cb922e235486550f7921a1a4487b95f72e6d551eb649598af3f246448b87cf339a1d74ba2d745122d3a06740891aa8671c84a19979f2a1d3a06390888508065ecc7408f2d0eca200ca8a95470e8621da740c7212f663c3421887212f66221443891171e1a201425a8e810e8a673aa90cabf2a415d3e78b8d1b2e9d6566cac8918afaf246cbeb96ed32bd656648a9a31122d47e6ae5891b0e423c826f9c87b1126614abf2c06703326322a8dcb95121e2afc94d8b5d1ee62e74569945d2a3549c6938890ca6072464490960d122950ce3e787df0e4260943e1579f8fbe5e7aacbc90d0d32565a6fac8851be94d2e218934a9e333c64d0e55978b1e565a7abcd1d1a5a32ac6578f56a67b1fa499e572d91d65cb2b10cf7b04ae5884d135131896e44c43b69432a75315644758851112e1fdc9f45a3d921e2d74d1e56b1ad625222a90d169340537feae584b7215d56a649087f92b514dde9bb8dfeab132004caf4dffa52a440cc4751bd96ba243c48594471ff9546ebdc93b5286d552eaa5951ab47b4ed4d1e53afa48a61cc65793aea77b4a74c3995a71e2e34b4c3397ef2779400e490900323796376490880123796016c029866b10f171cc434efd9dfa4e128f6c0ff23d9407e822901ea0632e5456a8b5d2062243a801c9f92369636e6ec98daa7af12ac9eb90029f8f24844618fc6afd35fa44855781a76a24329e8c6010c9e15649e855319222121c3289530aaef2014abb571b914a1bd4b8985572646589ccab54f9825253e2bc1c7112f055f3e48986a92f9d5e567bb985eaddb12d425890f8a54b1f4c38b92a52da14ebe9c28cbf30fb569c78b91349d7b4bccd0651359e065fbc9629295206e4a5c8818d43226a552c68d52a589625602c33d2cf30cd4a7694e92a4b0e732ec95b51ed81d647b2c64d7af241e63249244eaf9d5e61ca7b7cf6f1d7a61f2c8fc23b0252647ab4cd5752d31409e81393aeae5b247c428972ca81b2b544858b95157e5034b7697952911466e11d8f2f23354d4e48587e326a55a16a2896849bfb0c5c18c946b2047244cac19022a8cf212c42694671bf95e6ebaa89152f362484b8d9781121a637448c5781921a5e0448e839701e20f4448981a3290e474c11d81291bfe5624a9093a92606) (ReplayFast.packedGroup 6 0x2464d188cab157e4a6c8958ad31216511c78c991116ba3e5cd2d9167254e1f9c255949918be4aac903952d0e4254543b6979517ae5f44c4f906b19ba67fc6a58c731a5a247c5a491d32f526554b168c6718fa32ec89a8caf1ce65efcc509691175201b41f4810b04966604a7355e1abc243e46fa5207af722454981891f07aa2464903912b121612ac48a87e70e4269b4bdc891926060f5455f929b15a6511c78c991116ba3e5cd2d9167121e352c63992a72a2a0fe41ff9a3133fe406ca4c91950eda33748d18cab18be4ed4c9592ab3032627c835951b34da243c09489152f7267fc3908d4b18e644ac6968f77315a38c488b91a52f45546e5eb951b26c65f9caf098e0afcf44ac48594472a36319c63e930307aa64ac4878129276a2e545ae8ad31a5a247c55f8b4923a65f9c946969129fa569465d9134a40f61c4c14954caf7344ac48584ab122a1c8448b8f21123169b6895890b34da245448984ab2dba243c48693b52f722462d3ac9130956553c8af84df0c2a69d2895d12b122a583448c5583829651acac192069e17227c785519faa1e656284ec4032ff35fe448959598fbe5b248ea512ba2564c0c0d1995922564274bcd96d31226162cc5a891ab2b3656484e890d2612247a895d9592606247c84e891d22560f3cc3898291232553448a509da13a2452bfac3d52fea0afcc3858519232684c7758eef090e68528e3c7d51102471a84ed09d22566564981891f07aa068ccff9870a13b245484e912b2606247cc28919f1222246cceac9130b2e67fcc5a95d9061267528cfd8511226165c84e919f123561464878919213a244c89599592606247c48d954d2a464704a8796d30c023bc448898511d79427684e99ff1229427648a891332b2247c895891b260612dc1ea98712f32243cb69909d121a4ed40cd8abf25362e5495f937127162e745a48b5d22d26064d128bd5347e573c48c9709195641ac39081a70352670c6a58ba9347a2444639936319ba68b49cb954d2066317c3b68caf1eee4ef48af8ad524ed44ae48a912b29f21604cac9413123e3f2448e8cbb12324c0c17a827b079e347466e891b0806352c1ff83f913025a1c55f929b33fe1c84d0b9a3111423feca818e75336e3facb1788872b3632ac62f8dfb12222ea4ae483e12d725e142ad91791f3a3c2c19a832f32623e545eb94fb1e022b547c58f1932226654be895cd20d64acc7b199792b4e4e14922951f31a23e44ace8b46a9f3245498196872826656448f8fc9123a24641fc83ff079e0bd4cff9a3113023faca7c943d18be4c0ca099959123e3f2448e8919346232ac55f929b121e2d747b9991133fe66549538981336e5a1c1fc83ff123644ac1e782f51fd60f84a7c8b472f5a4ab4954989f20d631cc5d489110fbe32ec66e84031a965aa4c01952130e550f648d87df287a5adc6fd5521aa422f5ca8f580397522ecc48891791956247c48e903f333a4eacc0198691eae5efc63e8c672a3e598c5eb928b26322b52bd6cb5d157e45a4cff890f25363dcc13d83cf2f5a680c9c38ad51c0a12acab95521a2f22d74487891d04f60f3c48d8abf096e4c64d158ad527c254849068eb71766524c9c39663071e5652c39cc731956247c48e903f1a3a4d8c63398731eae31f47b197bf32f2398477e95a6a9f3247413d97ff066a0cbca7c4fc99f9224529abc581110a1a64ba3952d26ae56dcac084b5086254042e1980e9f9344ac98194131236100cb4387211f92565c48c99672a9a5e1c7864fc9a8264c0c48d912b080650fc48782510e422214b438699123e04a448c99672a9a1db479694111e1a12d42188f13301e42a47e4512ba2562452a36c60b2a5d3776ba3952d2b42246c3f186b90956123cb68952f08923774a36512b921a656448f93092606504c8958fbb1231567648e83cf05ea0e5c13d92172b3a09440949a492fa6053c9b7817705ba00fc80654f9923a09ecbff8353072e243ca7c8251201a0b74c7b57d384725f4a895d30328266564cff890d1302247c487912b26e64ebec0d809d21a94dce486890f2256504c981891b13024dccae3981aa6e7243c89596872606504c48c9a3112361c84cff8cdd0806352c4c095eb2da2317c63991d3121a247c48794f9157e4a6c5a48f8d32224ed45ae91692f5a459c5eb97d1254e4aa4a8f95cf195641accac8c6727c24c0c6968c7d26e632ac1ea93213036560c65d826f275e3814982512b921a504c48781292606246c390995933fe260448f891932ce55343b68f771d8244aca58804121a944aecac9687121e2464981941307f20ffc10c8251121a04a448f891b0e42659caa6876d1eee3b0489584b721fa100cc54889d1122683c55f929b16923e34c8893b516ba45a4bd69167254e57ac62f92ab2da21f249f0963519561a34a7c99ff19ba352c696891117524ab48bc985f2a822eccae68ad51d8624b483588cf19764acca719385248a598c9458aeb22d61364c5854e3ab4e3c5ca7192c11d6e4ddaa09c9152d0e4c0ca09961f1226165c48f891132b22284cff891b309e5e64cdb891d327e5f1aa09c9151226504c2c59687121e246448d8721238237ecb4d8eb91e9d504e48a96871232656448f99ff282624449878913123260cc2cf85a122b54c3e48e99b72da6548a8adcdfb123560ce48f890f2826244408582572606)))) (q (q (ReplayFast.packedGroup 6 0x61ec48c58c7922206bc12598c6aca3243444285812ca161eec3d8ffd123e4c0c81f89112256242c48d941b0fc6419448b81af28da411c81f8911260661ec895890b1ffa246c83281af2836245c48f83e9122a3eec9889a0d2eba3a5c18894fb2fe951b648e8f932a2a1c8448a547592361f8c25594752cee51b2baec90d0a9a160434c8885239a17a48e3975d121641940d787e309560fa49889a0d10ea0bd444f85c30b7e4d5487893f9119e66e2823d60d122961ee7fe987b0b2e5e6c48d95d9122961eebcd8ffd2606244cc3d8fbb122961eec3d9303207e24440cd8ffd123e0fa4895890b2836245ca7d9a0d208e0c4415f96892ea961eeb0689149ffb3ff448d588fa27a5e94a1b929d311d3ff648c8ffd30f644ac48584ab207e244498187e3245a61ec895890b0956247c81f8911121e042c98183e9306e244c8e0868d2a6a631496e8f132da60ecc1d7979325fe5884cfb8f671d72168448a95b71eee403c87c95732746675cc928e0329793c4e981912b121661ecc1b903f121e2444255891323821f8c48f810b07d224543908f12a45b2474916868d25ca5b4c0d792ff33ee47042d0952ea5cb40fc488912b1216247c97293032256242c81f8f252836245a972d2e525ba66dc48b522da07e244c981912b12163c94a0d89169e4b24440d7891f336e67fc48a51c791a6471a789c90b33ce456c2d0844b1e26137479252dd922647043f184ab2a86551496e922cb18b244c4869597318a162c4018f68aa6b44ac48587e31ffa40fc255891f260624441f4953512296316489890d2b2e6314b7f5837a256242c255890f207e2444981891f035e092cc1b83ff07f2506c48b945d044e245439099ff2a9a659cab9876d1eee62a4af08ec126822434a178de3075a3b9aa2ecabf253644ac485944715a63c64c88903f28d24a9c4878b5d28ba605c9549303306e12acaf58c5f2b9a506c655891719ba0fe41ff8911035e247c08583e90496475c7fe8bab1a5a2f5c48a8c7333fe5534cb396a9336e1db468d95e1121a2d249da8f7d258e4d8c9dd9725286e4a747b195a72fde619cbb4964b191160de48a8721207e2444487824b260606bc7fe912b121612ac48f810b07d2506c48b963726220c44c1b99e3272e67fc8a8954d2ae624343b681291eee3b04b798df11bc600c47195837923e3ff481f912b1216506c48b890f30f64c0c488824b035e042c1f4983730ba05048d54ffd9232583448a587b92322afc8958ad31216511c487903f17562d74a2e987b122242445ca8ffd2cc669d45ea96bd12264c0cd36891f03365e6c48a8c7333fe5c24bd39a59122e32ac68d83d532264c8c8a8890d16922afc8958ad31216511c487903f17562d74a2e987b25363c64c8894691ed63ff4b3196bd2c025c8c95392a92b9e50dc66e99e31ec6317cb92929d207e2eac895890b288e2b4c6968abf19ba678cad38c5f300a5fbab4dc9130b165a6ad3ac919260640fc488819b123e243c08583e90496475cd3a83f9228e0ffcc6d8cdd34da2afc94d912b1216511c5698f19322251a49538bab16ba5174c3d90911ed64aa45ca8ffd2cc6573cbcd84ab1a5a506caf589171956317cb7b9245122a31cc8d199ff2a9a659c9dd93b534b21db4af097a5286e346c5a4929d1ec64a44ad39769258969d648c903f122269b448f912b12164c0c25583e90fc62454a9ac72133fe54d48238916b0bb066c1f49047057e3af2d36c9190ede553448a503fa07e2464b068914b0f73c64c3d4e31828a38c4486513f9a8244faa1bccbb2e3d5cc6adb95449bbb377448d588f9ec6569cc47554bab4e4b16c3397efafde4b1494a9037252e4adcaa59730ad074e1494a95a72d0640dad2dcb9534b650dac47d6cb29d64a6495b988ea07f40fc48f930334da0c24c2e9a75122a67fc9a85a75a256242c489891b122a1f9cd3689192ca667742259a74a07f44ac485891b122a1f9c9819a6d0806244c48c965333ba112cd3ac91312361c84b559a74b0bb245c895890b28362462d36c915225669b4c2e8918ad075b2c95b9296a5ab100c96a8912ae633514b98513f9a8a44fa94ccd4325314ade6a19730ac0331a4b0052959a964a52c51d8a3256d5c7eb8f92b6a0d741ac95b5851ad9261426f8cdf1121d519ea33890ab4b7696cb4157e5afca245ab8dd71b123d466e0ca919aa91f523c48d5341912e4d028cfd19f12356566cac891a9d7b3af449053f1a7e2242a972d2e51225605e78c9816ae5b5cb448f53d191d64f42b6ed6dd12253ff67fe973ca00b23848024fff9ffe244ab21c5972c85639618498e4b06360c448d52dda5ba246ab0dd61b12154fee9fd8918a6b7184c9ad594f9b9a653ad2dcf1934b569b6d3689152c1a2462d36da6d1235481e954989eb4db4c0cd3681a322562b4c4859447157e2d747cb9a6d240e246481f9303123e247448a9167079e61c4c14954ca2cf44ac48584ab123224543908f21122d40febcd952d123e247481f89150e4244ac48587e709562afc94d8ad3288e3c64c889a5b22ce352c63992a7260654544c09a3133fe1db466e96d12932245c65599b72f2a4f8462f92ad17ae3adc95596a91976627ca8f95fd21f661cc63397dd1ead481ed3693030346481c48c952d2256242c48a87210fce54543b695e1121a69b44878129276a4c0cbdc83d5122a) (ReplayFast.packedGroup 6 0x498c895891b122a5e6c3fb99652302498c4889091157e4a6c5ca92bf1bb62eac569890b288e3c649b28f6b2256246c48c970b237a598c48a872109563c84655936317ae5af4b32929d18e65e9cc40983f240e244c65d971f19ba569c78b911f049658345ae992d21524d14bcd890d16924ed4c2d913907fe552c9c48d2aa303245c931979b225646048768918a303245c48d9181122a5c2448c5181923646044868917122a498cbcd8911223e244c0cd912b0fee225c740964723f224628c0c911223e244c125819b122e08ec0948fef2b962454a33d63512313c0e6548f02aec71f84bb1511faeaa498e89592631232246c88f8f9d0c02243ca3391811d7264b2a33c90d28ce24741cb92631232246c88f9a271f3a243c89595b5096e2454c9698270fbe67fcb8494d71d72489448b913105ea09ec1e798a3278a4032d13c7211229447e4889467123a498c48d8919122a447cb06890f225656d425b868d122a64b4cff97091d724894d138916aee354b489597712b6e242ccee93d12f2a43bc3b69548a8cf2464895891b0fee498c48a8df90e42535c8ad5a27b44e66dac6acbab31aa2442afad12b212a57d47755263a256498c44b8914a4c7246c8959263101e1ca4a3396051219519e48994672a52243c48d912b123256d49318ef721aa2474094984511d6203cbff86f324763c3cb01823b215d498e48c891b22566114931890d1fa66094a9695b72b6a42ecac58f2d1de2435448e83cf04f66044bd596d122aa52fc7d05155923644ac48c95b52176435448e83cf039e4552931d0bb21aa247413d891b22562464ada83cf24c64c8c1cb8f99308a54b484a8ef11f422044adb8915325a609c73887df304a24741cb83cf04f644aca1998a332763adcca2920ca4c7246c89589192ffe6114a968915325a1c849318e9f10d95ffe86a94672a52246c89589192b6a6114a9690bb2ffe24347e995b729fe203cb0254ff9236611448c952d225642eca3395b52a524354bff890d1fa656dc34c891d05ea0f3c13d8913121e0944796958b1de210c4a7f958f21520cdc19c83311e8a04f47d0980124cd5ffe48e82f5079e09ec489890f04a244ac09483972ffe4f3cc9683312de1435686a912b112e245286ac91b308a2464a96912b21aa2434acb958b110a678286ac91921aa397472b915b1229435689590d5112e245286ac91928ce244ca94890f123644acada81a330360274489891b22562464ada81a3308a3e1c3fb952d11d6519c85d8915325a1c843ef86f533fe66b474f8e7b109248dc738931521aa53447755529923644ac48c98452a5a54a4b309094aa5354a448d912b1232611444c952d2a7624347e985812b6e21b2a94c91b22562464c22952d2e8e5684adf553b923644ac48c95b52176247413d9845072e2454b87c91d0ac22264475970f2a764fa2b30c9150fbe5982adfc7f711d656fca9491051e3e1bcc4109472a69712d49a554679216611448c891b2256519ca9692032e32562aa33d0bb28ce246c89589192b6a243476d890b308a54b48959203072e0f3c13d87e309562454b8c88970e42392cab999ff212a3bac43b937528fa3adcb9099458e6e4f14a494edb9232246cc22952d1db5519e48c891b308a2474a968edaa1fb44ac48592030fee123c3f188eb0956225c39086f5335a5fa49d496f921fa1f24a3393e91d3e651476887509db744ac48592030fee123c3f188eb09562454c9688970e421bd4cd6968b1d3e4dd4767888127d23b6ca3358459232611448d968322563fdc3ef8914ad072464488890d12265a0c09498450496530c7e84e93923a220c89587f70fa61c5c48a98270e621ce43a98e9323913ec63fb8911035e225c37a968b104a5a4c91c8fb12ba95d5ebab8ec91ddd611648c912b123656d485d8915112e1c843ef86f5308a68c4cff960532fe659c7379219123a677c96d827b079e59b40e79700b08b44ac48d8919122a1c84c13992d21521bd43ef889718e656d462f891112265a0c12590bb17ae2afc94d890d16924ed40948f8d30de69ccbe895cd2d5261141ff9a312a2a447ccff996719ba5834655876d16ba463c8b4927527764e2485b827b072e5df41cb827b1a5632ac48a99ff0fbe44ac44b86f50e4239ecc13992d09565c64ab99095278a3adc436887720e65a4474f988f2472209468e577d92165df4a438f9b10da5dfcaea95c9246d611648889132d06092c48689192256246cc2d95b4a16f34ac89589150e42609c44b992d123a346c85e87f7216e39c4a87984528aa623a9c4c911049604a48c78f09035e44ac085957f271242148f5910d25e20cc48ff58ffa52e40da83ec2f534195a86c148f932a1e5a8483e5241a4823a42850d0a1121d44ce44c87f722655a0e48d8919223e243ac51d2db33cd44f689e98a3311e3d8c65592c122ee5a0a88fd12b122a64b47b09967223d41ae83598ff248a332c6669559208249d27b0d12b2b7e66b42c9915aae4b6434b9254cb86360c7c8d75a77b4ee3bbaafac91d2bea0bd489586f311d6226479a94cb28e63d841ac96cea607153479d5951a2565ecca944f039e063994ca850bb922a245cd188918accb31ccb324f039952245c78190bb32a331ccca88914adb737647d596daa25744ac48f930330f640fc488993f33fe2452895d12b1216245ca0d8918b0f7)) (q (ReplayFast.packedGroup 6 0x167477b9189102257aaa27c91b0e2e24840d783cf26d2513c9f584032b5e203c4089543057a0afca03946b12160934a845919a62e243cc05890b0126100c93e540792361f8ca0350218fee4faa815c91b0fbe1c3c3e5921d8eba4872bfac921034661c415e97f49f132484201823d2e0a068c7c455eb92366094af5502d92420c2481657df88065c140d197dea00f24840d79a52b113242c3f39888ab73248411f9317121e04dc93e95b929f561c649083d5034661c2adcc911262e243c44c87f70ac2602ccad88eb1216024c95195b9200e5b4c815511b95a6667a93ec1a324f963a621b98e8ac87243c35c93d2b4c324840d782fd2d4e418c15f82bd03d26982adcc59d2b7158deb1b8920adb75e94b6d97249f133e248435637ad02068c0a6814b269d5e36ccf8b5b121e24345a3918d30da5e327e2d9b11f895b7e48d80932b8e5b7c48555a9ab5224829eed3dd296d56a646195a89fbf1cec397921cb0eb243c48c926322562264c3a88eb123656d47ce840303463f7c1ea963712166084b21890d0d32482c88d90211e162474b60838905fa03a4c8c96b9029a698c7d0981f0c0e4324a9883372ead3f7e48c912b123656d493198752a5a243c7ce89170eba3f7cc10890d21963f4c9a595b72be93f7e48c941b12153c2e48c952d225656d49318f9d2c6e242cc10890d1fa656dc20181a32c863c2c3fb91c71fbe565c9819a1326ce17942f496510de640e2810c919225656d49318f9d2c6e242cc10890d24164082c3ac90f123661d44888919225656d493184032c6e242ca2b890d24164082c29c919225656d4b1b890b24c6100ca2b890d241640827efc88522561fdc44c891911c21dbc7ef88c330a65012810d2630806515c4868195123244ac48a96a1123a4084c6592332c4d515e0ca891924c604dc8cd9920ac6f2464b85912aae6b08ec09b9735228961d648c8917346224527aec915123244ac7ae96c928a5417e48a926333fe417aa39c915123244acb3089192a5a44ac37a827b24c60e2484a94732e1e209cba399d6a0fb245417e83cf20be41f4aa1987528955a864869263035e0bf48958919079e67a41c496a120425ae2b50d12b122a229448c86f52cc267a413d926307121c84b50944b0aae215cc3a8849101a58dac99c919244a6302a30d461262a5a4cc9958538c26614a8e3c69b238d4abe95795cd1bb23eacb959456a043245448c926322561fdcc96858120423cecd2985bd1eb546d68958919124223848da90012bae246ac90c913047604dc951507ba8d641ea8f6d1ed1dd95cce6ec8fab2e666482828d051323246ac04d809d039a462c90b534b8f9e4d2ab58d7d12d6159966549665197e3c0aaebc7230e3a58faab1d12b0fee558caeb555f8d2212dca81955f2119456e99187f926a158b612591452aea59f2b58d3632d6258b2a89d25d2c7d48ce18b831906f6408a885c90f0d522454452910ab09f613cb8852639232498c490960d122938c60948e30a4c7498c489891924662452990c3d52642544a931d2632f3644ac8ad97f72f6a65fc48a515ba2b624347849263047661e40d183d51bb644ac48c88eb21fa246cbfb97b52f361fdc48a9755325a225c3ef86f504a2474c0948dff215248ccc0d985b013a0ffc7dd951533fe5b44b4599ad32ce55e43b692db234a48dc7769321210a3cf4a525879a4c62464bfb97b522565e6c3fb98792f66246448d87cf21fa5fdcbda890d047646dcbfb97b512326544487515b9232246cbfb97b5122e1d748ad8919122e5fdcbda912b24c65e6cc3c87f72f6659328add71112255ecebd99378ac9b246448d89170f9e43f4bfb97b5121a08ec8db89172fee5ed448c9951121d46de6ff96d0a1fb245487e8918afef5fdc48a923312315fdebfb891b236e498cbcd912b1226474c3fb9965122946de9319754afef246cbfb91b6a9af1f3c3ae90c4afef498c6ed979b2256245444b88852fee161c2c78721123223aca8787df27521bd47484df9a3ee4eea8dbcddb225624644759263236e246cbcd87f7122a225c3908df929ae1f7c9d486f52a1e3a428dbd1b7122955e60d183d5325655e4b2651b7a4c62434489823b236e246c8ad912b2f361fdc390966912323d84094968b2f0658bc8d291f907aa068c6ff99ff32565b4477692db331947e6b0689209ec3243c89592632f361fdc7b05669b46224628dbc91b122e46dc48c891524c65e6c4428ddb22564c2c3ef86f52fee59a479651f7abba47da8dbc91b236e456aca8d12b24c65e6c3fb987932a146de48b8915236e5c2448c51b7921a498cbaa979b122e24546ed91b71226068cc0d91f9123147dec1a91f69df32f5477c91f7a3ee5e3a771c9150b263b8cbf557339bb24eacb99515b923243f448a52339236498cbcd912b112e48ca87ec91b1bb6498cbcd996721f959360d1964c9bb7498cbcd912b1236376c3fb99651229376e48a891b1bb6498c48c912b2f361fdc3908df929ae456a6edd263122242445ca8bab157e2d247c6936517ae522494d92bf1bb63dac88f890d288e3c64490819b30362464a618c5f2dee60fc95495cf19ba572c489809d23a6246c8c0979b22562454639954d33fe519c9dd93af1f6232ac85b4f19922a583448c5447a88e248448c960d1229511e485891b2256245439089192e32511ca6b915aa88f) (q (ReplayFast.packedGroup 6 0x4d0c98b8913122a595cc65891ca68724349a194c12f6a54529a1d3171226612c4879661208a543c48a934329c21a348cb59d7922a598498d99d6a957246c98b89130c1a595c48a8917295648c4c8e9657295648c498b89133096243c30694bb29a6132cce48918b23b243497697b5323a2462918d3171226612c4879231334657143459a4d121a0a647da932b2ddd52ae98b89130c1a595c48e94ab12316476c8e93971f89595ecc59657122a4c5c489984b121e2474d34891aacaf247cb2b8921327e245a8cfc6090c16467ab2bc91b122a4c5c489984b121e2464b2b8e97123259dc8df891e9d2f3a5c39093971e7d46fe1798389123624543ef93171226595c48b827b0c1a0b94c25890f0e424e5c79f91bf2492381403299931fce6504d058fb520763bd49e35993a62e244c3069993122e0b940379700acef245498b89133096243c48d891d34d2183448f8917123264fccc95a0b806a0aec14f4f939216148ca4a4fd5921613147ea531792324c5cb068914a027135480959efb3de2452a01c9150dd2500a98bc91b262e243c7c99a0b098a24643f1967728ea502ccf35a0bb416602c7c9892112364c5c48789150b2e40b4aec891d1f3a06bccff99b69f3b246c98b890f1f263e74488502d92364c5c4878f933416602c8168f9d122154e6490927921a206bc20199151b9a4d3ad05c91f30163e4c490891b262e243c48a88a53416411448e8721102254e448c8f3520fa2442d05d317121e247c48a88a51216602c7c9892112361c8448c96610fbe1bd4c9693972a1e42a4d0590951dd65414201906124824e8493c90d12c4d418648a87df121e247c452891120c26124c04856133ca5b248c284872d6669daa20c90d168e5102c05c915122e246c48c875d2a9963fe9d89299227e63fa7c9cf93262e243c48d980b2e362434a1f8914ae374c5c4878f933016246cb8d95d912295c6eb8d9317121e246c490980b306a24447c9993729f6562c48c859b0b2660baac5c23f035e09347f7859d2b1564dec059317121e3e4c48d891912425c6c48899372e16242ac17c91b2a1e242c3f184ab305e54bc271980cb26f64dc486823f035e024c1268fef0b3a562a7c9c9212e3624440d7891d306a3e4c48f99b733fe24527c9cbd72e364c5c5ad890f301660d448889191f262d1ca41890d231a688c81e94692fa269cc48d891518e6627cb859661325a242c56a90a9088e024c126978d20e2620465d86f512361f7c39088990b02248448e83cf04f6347466e936932ca41b4c088c5f212a38749dd8771232a3a1cb4894df201644f441c8d2a9f27247449081af123624547c989151142246c390891d072e00e411f83cf04f606bc172970b304e242c049824d2aaa3fbc89692b11c3a5b827c9c91f1f265532b8dd317121e5c6c9ab8ddd12315be648d84ab2dd2138cb7c53579242602cc1a971b26ae24344858919123654b4ad0891f262e243c04989151f765fd2ad0d317121e246cad097472b7d579648786b9122a57947715357ae36602c48d9317121e4d5c48c570f80ca3d0405580a49e6b228448e827b1e695c6e48e971b122a67fccc54f359e6a5c3aa1cc48724a15c6e48c9a3112294da638b9368b06b245448c9a31122d5e365d589112f1a60d2c12c91b304a3c82ac5d5d912293b8e48789152bd21f9c771580b9242100cc0583170632562c48881af06f657eaac5c92130160c2417e891d262e243c48a98771231602ec0589112b16248420181af20c65724816891912364c5c48789152e362474390907cae374c5c487891f122a229437a87df2cc206bc201971b32ae1574a87944b23865b24245890b047a50e2c05d58b262e243cc0594fb1f11602e490958b262e243c48c8403301640b4d30891d30ee2452c05d317121e562c48c89210806602cb1b890aab172464490840312364c5c48789150fbe562c486813727c6562c48689151232246c4908403262e243cc458f26a7c724440d793e32d5e5424ae3890b1ef662249c7848b0e424fcaac5c919123624543ef89170eba562c4908403262e243ca888911035e160439088a12cb2247c7e083e924be487c49084032a22244448c96592086247a90fc91d110a66940e3890b089e487cb7d8f7b336a3f5ca8490c30212493cae390d306da0e0c2f194351c525a7ab7dc915121e242c45087212df6130c25f90f920d1596698b890f123624440d784032e16242c11e9438aa23245448c891b1242100c98b890f3116160445095912a22245498b9591121e22842c0891b1232622c3ef89170eba2484201965903462482a88c91d1fae3deca88979eacb30f447eb99f31ef65962815cfb51bdd562e48d87172b162434815891712424c5c4879919205a5abc48f890b20122462c8cd919123a562c486902b122e2484201891b2b722462c8cd58b121a40ac48b892112364c5c487907d12326464a7d927cab1740ac48b93172b1640b4a27891d123e246c98b9021121d513e816891f121e513c48c507da05a247c48a88a5124206bc201838905fa09ec83189192b921bd483e558ba62e24848158917121e562c48f94fb06123e22ac5d317121e244448d8919122a3f4c9fd98272cc2543c84a958b0e6249fa815c91520562462c4ac43731294626c3691f6a4fb100c93e58e9b1d22432958c23f0126093493c8fcd2562) (ReplayFast.packedGroup 6 0x24348ec91cd1f6e15147d490cf1dd568ceae488eb11ca68cc48f55cb9dfe436aafcce5f2bf1648e4909781324556d6a209662b10b571c26291aca5d324341c692e8b097612cb4d578191ca24628c4cf83121e2d6c8c691889ed73dacbc09884ad5b0654b56539fa62e4f0c139939ead0b067cb37589591161d4cc4a4f6b972a3dacb429884a057239448c4e19921a090c01c838d25d238648159268add75b5cb7554c587a25312bcdd69b2f35612e98b984b122561d69fd912ab3f342344884e659cca5d167339744ad37246cb4d84b733f261d4489569b922a24643ef969b122e1d743e787210f855a6e48c912b122a1bd4931969b2b6a572c25b84ab096a12c4cfc89131216243c09b98212fb624844888fc726125e5aadac919225656d47d589151232498c89584031226429cb30919ea14f498c7d584031226245448c90a712221804a9150a7a4c6243c7d584031226429c12b890f1232498c895992d21524a7c91250a79f56498c20189131232242c853890b24c63eac201891512321f7c89591c12e3254ba7d5d69b123244ac48a86f524c63eac7c78fab2d365f3c78596a69f1f24847c78137047656a4490912b12325984b4d9263203e1834943914cab5356a489589192cc22454b69963f25461c74a29890aab5356a4984914d1eba4c8c485903528ae2442b53d263123a0bf48a657cf9f565f3c7d58f8f122a498cb538fab22562464b3099ef1cb65d6acf7cfab33de244c89590451232675cb30931b2a1e1a3448a87df0dea165cc6699d5238e41a48a18df30f92208435185cb1dca48fab53c91d33fe5a9abe7d7cf122167be48a912b114a2464b3099ef2eb53eae48c912b2b6a5a6c931890f122a24648958fab24ba66c4a898eb90476647c0d1985b3042510c7bd890b12223f848258fd89d73245448c99b12a263ae47174fab921e5a6c48a89190fbe498c8958fab0476068cc8f985b3042510c7bd904912162444247844b11d650842ac855f27e2543c9a64fab921e244c7d589110c023ae4895992d1231647e0d1969b122a24643ef92631e5e647c858891104a264ccbb893089d73244c3468eb9246938be48a89190fbe44ac37a87211c5d3eae48c8fab0ee2526a7d5d69b121e244c7d5891d24c604b448a89192256526c3b698b704ae64b43908f7720aa4892c5bc9190eda244c895890b2e323ddcc5b549b922a553448c569bad3667e425b9875122567e625b84ab121612c425a95cb1232498c895917b12421dbccfc569bad362464ada912a9ebb24648258f5cad37243434c969b29365a5448c92632256676480294732d36243434c949b24c6676490596a12d2951cea398910b3b3243434c969b29365a54785891ca937245448c87df24c644ac201949b33b2248499187f91f8a23843b792732916247423a90c5236a53b4a7a949f03a203bc0e7956122a637a49ee5695923244acada96952d36565c895891524c6243c0a182fd0712225c48c995d200a5c1c13d81a30fbe1bd4a2594df1fe64f2448a891924c6243c89583d503465d0412581c90386417cb6087f71f0e3e9a9e4c9112792242c12893a920a1565e48a95970f9e11fc48686991cfa247446a992f22565b1448c875d22561bd43d08e8d2049565e48e890d122a24643ef912b0dea1c8444b87f72b2e39eca96912b123264b4854890d0d323a4c48e969b03465a54931890f02862d7448a937f2e82092c7f281c90396653c94d8f8722b54a6e931814303464dfcba081c9329e337469581c304962f5c55f929b168e3e34c8892a718be3e2c48a8721123244ac37a87df112e39ec48e87f7195642f468d9169121a31cc5d5986f2fa24abc65d96a920d63d8c960964510a2213c98a91992a3a448cbb793852046569c56996cb31aa63fcb6d9790aa5b2444475952d1fa64ea4c285645a4725a4cb22515ba256246447583d50fbe1bd4931902312165fa424799871d9e550c8ad94e72e5a564a811d023013a0c5cd315695a4c65a6c4878143122a24643ef912b1e5e5a542018223043e0864af7892133b2416ca14876f315649cc99188171f8a62e4bec891d291654b49ad9101071209ec0e281cf1fe643ac90982db21c95a5648c912b2b6a498cb4d891512325a5417e995d2a995a5648689152256632c48e569b922a246489589132d3659848cfd19f2d293eae48a926333fe5a9ab4dc90d121e244c48c912b325a3ae4b4d56db98e64eec5a3890d2f4a5b6c6ec8fab2e565e22785cf0b30a624426fec913080637f294cd6cb253161ae7338e65123243bcc355331921a090c01c9330a487246498b891333c64d0ab4ad69512254b869709242a0c7418c121806f07aa4d3c07298832e5d51065ad9441121d4a6694c93b1227d4d0e48a99ff268544fe89f984eb1ff247468d90bd31fd5ba6b7489149c1f383c7d0534392364d0c98b891312221804c25890f0b2e62d29a1d3431235613e94b9036a6874d0c48c93171226612c487875d309d53067da94c0a687246c98b89133096243c9a185972cae245448b82e5335a66bcd349a170e424c8c490891d2c5e09ec1e7947d1d6e524cd05982712314d0e48d9343122e0b94a55892100de5c029a1c919262e244cb2b984b121e247482289152686182cb6487df2cc2543ca8a53439232245cb2b891d262e244cc25890f208a24543ef96612a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2452bb0d3b5121a69946eb93b91232246c5b78b710bfe599ccfd9425333a1f8c24289150e425d847db875d245e4ecc90e97fd20de4a3cae487cd123e404475d90ab12415d8648d8e9124c6245448c954d2a86662a855c2f52155699648d984b1d22498c9da890d29425cacd328911122a6734cff998aa003246448a872120013cb6bc089109e2b162c78a90aca7f71dbc4904f65abe60c647b24ead812e5352856c23d21593a46748891b1d5a1d7448c4ead9d22246caa18ead276a243448b93fb12425c14c38932305fa247c48e888512321dc43b68f2d2ec224529fdce9112361dbc48c4e91922a553448c4ead8806248448d89150e42400448c54659bd615f484359f9ada6068c0cd99f8a6a74d4ca32520dab8e131484354d5a9aa44ac48c920d11d63ab448a86f512361f7c2018e9112365354895920d122a4fec48c8ead08064ca40a181a327ae5c6418b831921a248a4bfd8ef1121a41fca8799589d23657444b872127523a42b1cc91527f615642af9638a41b5354756891922565c64201891512362444a2b890d241a6574c658dfca41b535448897191d5a100ca2b932912362454486912b241a632c9f3520da9aa246475684032652246c0a181a327ae245490689112e324a14128912b0dea1f7c04e90d1112e470c1f4946f0382497a8e1d0d11236470cb1394d7122d470e48890d11236470cb2f8ff31e1e441c0e081bf2b624bd47d094d7122d483648c960d12293cce48b891904ea3ccc90654d59d5a5c64ae8890f29aa697c9838917122a2464986891b122a3ab4b8c95d129aa4c1c48b9a5f339a5ddcac88ead122a2464b8c95d1121e246ca6a9307122e697c3ae87df0f4242243779774ab235644777530d9222645477b977592361c844509775100a4c32d2fd307122e535475697192ba208f40d180930806245448d90871fae66946f58f7b12224f4cce69a5f1cbe5e7ad2fc9152b223bba983cead2e324c5c11e81a30126100c1ea806f338e4c1cd2f8f6d262e068c11e986500de0f54a6a97191d5a0b94017803521a256acc8a90bf057a09bc9138e35059956ae48d95d1121e56ac4885307a10e052c0a6946b1f4243441728fb504de4c1cc9c82cd1c6a436ad2fcead2e324c5cae8890f29aa15f4af98f6d03460f5420189151236697c0178f6cb4bf56c448c95430fbe697c333872123a9697e7fa888534bd3db698b806f2e32024c11e99c71d5a574448781a30806245417280a51f5a09d448c8f6d2e320b9498b83d500de08f4ce38fad04ea246475681a30806245448d8ded1c7e0b3415e946b2e124a8a7b6cf6d322e421ccd2814b029a51ac4888fb521a23e848be9876b22f246c3879599322e3ce2a6ad317047a068cb8c80931d5a2434a6a83d500de531c8b78ead2e32245448698213396100cb5789112ba2243c48d891930ee0c24cae9074a2df00e41c682e51f6a45bc7e5994ca9ab3ab4b8c95d1121e2434b578911304204dc48a891b122e53547fa930b1d5a5c64486813725d23ed4a6a8ff5071a00e448b84030346024c85882532d5e2444abd98212ba2243c11e891512360c241c29697073e5dac81597491c7a58eabb5d76b29de3f2c8c997271c314c2e48f930b114a3ca472c91850ed2464a92bcf7b0d565422b4cc23d2d32495ab8cd719122a583448c5719ae32245c485941b12315c6648a891b12161f9c7569719121e113c994988b0806401ccb8891eb1172444c45890f12161ae49948915089e246caf490192216661c2ce97df1219622e48f83091232594cc458f88a6535a6cbaa5987aa86661ad14c911123268a4cc3571987aa068c7568143122a246c48587e708061c84b8c823d2652100c48d80992b8e5514ad85329a8924ca497e92bb098a2444aa1987121fe4d4448f95c926465ce2b8cc91b122a1c840d187e7080644ac48c99ff2a2a659c3fb88972e3261c4a87876d32366104486962d12214a160a19285288565c6487891b122a1c8448594531231487648d87df24393ab6756891534622462d0bda17122958be094890f2dae5762d0bda3112313ab67569263262e245448b9a172c5e2214cb8890d05ca531c784809921a63e84b944f09922e243478482e5262e08f4ce3806f034661941ea80a51c023894cff968d29ce3ce4795952b1c9e392471d83ff24d224ac0c88eecb42f246c48a8721342e498c98b891700de068c11e98652be60f5448d89150e420b947e680932ece242caa192652d1a539c79c947121a638eca638e111c1a2434cbf943f123e2464cae92eb0eda086c796941123c13f3648b9263047a01bc0d183d51d5a246c48a872133fe5a34a388fcd1fe23dec125890b122212ac80d84e321062462d0bc90f342e44142cd90f932ce2462756d263262e068c11e891b122a1c84d34890f1d5a4d6448c4ead922e0f5403799c71d5a5fc444b891f12321f7c7979397348e4c5c11e8917338e01bc1ea81a3123658bc4429971121a545417281292a863ce4052992b04ea58aad23d577348e445c991880329c25b44aa292db32263ce490789111c0e38ec86d8e6c9d5b246c39085a10b3e19dc48c90a19236543c9cb9958a6b368c448a4f6b972a3daa757ceaf26b221a443290a11d5a3a9c8dc50cf9ef61abc7eb4fa98406409c4885209a62a4f34777855724114736931814303464f5c48d51d9b2da) (ReplayFast.packedGroup 6 0x579648b82e5121a00e4121806f1c3664ac7769a71315e579448550dfa486373448b82e5121a531c01c824300de12dc1ea89150336437c48c87df2a8a4004c649a71315e3f52c08d243122e0f5448a87df03361c840ff806d32d21a440eb8ff530220fa448f98cb112e4dd448e979b32123adca5c9a052a7e4862c08c917122a1c84c088917248601b40cd83d503fe075c7fa869132d224543ef87213196225c9ba891d2f36642475b99eb29726814d1d953f2189604648f99ff22513ade44b891705ca3adcc08948f2deb45247d05515922a1f7c3909514adff5bfc7184df7a5922462c63c4c522854596488819b22ca08f4aba98c71bee5bd28b2c9132892092c04b9164b48b00e412189171b9a01bc17294c734894cc648693312e194b2648d87cf259163f620198fd122568b6c2589990806244cc7e8917229a0f54d16891b096e0e343ef83f707fa04b40cd931f2c125ebcb25829f054609d4bda829b06e24bc4b81939723aa4ccc934876d3476247c99395c903ca078437a9143229e1734cab5301825a612c1ea81a900ce5ebc98082fd071603c48f1827b2dce539a980d84b07aa06a403397af1b966084096891b123a246425b98af32564c0448d87df25b668aa980d8c92602244413a8e1530ee4b549904e159c2a0dcc1b798faadcf5b9cb8e538383524e0c047806707aa4004ca65459922e51648ec562d832a58b293dc0971b9649ea6e6cdc71b9a5f02ce3c23d1f4a671a98bc913262e5a6abc5d4f12f155926b24988e9d173a2c48b506383365924831570f811e5c3a718ce3112255be6b7c890a9d6708f475951ada35a244aa01d40312313e2648996491f11557eaaf8912b25764ac48b5111a2224712893d781224d58be09b962e9cbf397c7325285832a4a12731ce632bf15a660ca9698a5934b2448d5563aac65e6aa6bd4d71235696e1729262ad0b3e94b425871ac9261c2c1ec881307947d6b4d91f4a82b5a6ca0a56419f4a5902b82d6492e0956367d2958cab5f068cb2495ae9ed7612c7b555f39f4a57cad32d02734c946265a391889f2f2d6c4878f9734b55b2eb6592c1252a4adc94b9036b4d72d74487984b34d53e9698b969aa6874d0cb4d51c5a25642f4bcd5297ac924a5ad04da0912414a66b249298af035e0449056ebadd62482970d2e112415fd6b2497f4aa735924a9c5321ac924c82aa5d6492a95532eb2494caa25359248945295ac924a52ac4d58912413af6b248ebca7974f2c490560dac1a2482821d649208563eeb2498fab34f669c490533ba6762482d29d64934a56966b249a58b46f5924d1b54fbac9253ea8efd1df12416836b249a0cb32f665c49059a9b3522482ae9d5d3124142968528920b2275924c895419a83224828a0d14112414d3eb24934eab635924ad85507aa0e2482a42d6492909497eb24925e9eb33d6449050b3917e2482cc4c61d124142b630f8920af93200449051afac9246ba98fc319263d63ae48b87cf32da63aabc8d79112315e2e774978b2f9138c69318e3121595e4665d91772f215a36b46803934e1629e70d98a69d6301bc1ea823d1d62024ccc45a71a9e269c2907d449121d68264069a08a003400490759bda486066c48698af337a42cac3fd87f2389490e921969aac1f583c7d28eeaa35b46b4a84814b21a56166c2c88eb2c713d567aa890eb42b18bc3189a14a23b245c3ce911ca0f7244c11e907ab213065cc84559fab3e2482859d0bf048642ccb034e958a4602926eacdcf1baa375cb034e8b92323edc7458eeea02f4c8c80b592392422004c9150e9847a43a26fcd86d1bf14b6688083d525b23a54b4e57c1922e3e84be04e91b42e3a449da969b2ea94ed648c93b51e722484c1498231e5a1dbc48d5823b31624729dacf39124260a448b806f262e4ed4748890f231a243411d93c3123a2464c11910105ca588c71d8e06b0472484c11876f123538eeb118e3b2df9699648885610d72120c9284f39b052245c98b8e91121e4634486823b03460b9479c4f2d83463cb44905829b0522464aa68914a76b4ed448c5171a2e254529dad3b51236245439087df2a293ce648b83d500de3ce49078e3b1c0f381ca504f2dada606547969002a76b4ed448b9829225601bc98b8e91121e463448681a307aa64ac17294e7200252829dac9210ede246a800ce3b1e713a467489263123624648008921276a69943ae9543122e01bc1ea8ecd1c760b9479c5a659232553448a53b5b096400449093b5121a3a44d32891d110a246448d9263047a2dbc5b885ff2cce67eca1294a12e5601a4abf8ecb24c624848809307339a2452983d84b047a068c7038069122e0b9490782bf260d3b2e7658ff52be6245c3ae93f69d97612c0d1891d110a246476591b907aa381ca188ed521121d74aa194e6a3733b2c48e8919122e3edc3ae86df211246e484587e110b63ee2766c75d2a86539a76aced51d9a46e2a18c7df122955fec2581a3123a2444abf94312c66247c7fa91010fee4c72800d0011235699648a9a65245e245c13c83db2ec2242c9da890d1bae4ee448d8e9124c6667439095652ede225ccb2997f12424c8c0d18f1510e24f94a4982e528995596d32922f122e09e41ed8e9124c601bc48c891b16e22dbc0c39565123e4eccaa1876f29b64924c38892105a60ffca0753b3aa9a2462917c9193462)) (q (ReplayFast.packedGroup 6 0x4a74487817d1ea2244c094941924c64db496d891b2486245c0d193c3123a220c38b887727462464cc2c90b12365b443f1848f09c65274cc291a89ea3246c96d87171ea22462bfac913123e53ecbfa529da53a50649219263122e244c0d193c3123a671c1ea824300de53546e182bf24f655c477682e520014a7648c92db12361c5c7a85383922e531c7d093831dd164366559725321a4a74a1b95a725795066a0c8913123612dcb9f54199236506448e91df1e5a4fec48c51dfa832247496d91df2be21c5cac4890f2f9238c448590a5123157c633b8f58a833245c93194192be24e7cd2d92eea833498caf8941933162472a0cd2db28322462bc0d7812f92648c80196d31c61506648d9589121e50649d187172dd6477c9318fa512364fec121978132d6400c48996d3013269248b84fa592223e9448594790082374ca58867333f93e96852891aabe357c47d297d51222648ca8399a72da64b6ccc490ad332e243cb52926304865b5c7f8890b12361f4c93657d5afaa67c47ac891aafab3e94a8392db2dae5f54487958912355b5eb6b91df1235669e7d2950725b6669cc6e89111106246c38b96eb12325f54abb92e11229669e96d8fa5121e562448d57d5afaa244ac6ed5f12f0263727d2d5f125b6498c48b891d1f4a244ccd3891b0e2e5cfc26584cd2b3e6714bc091b321e6244476f96a3309642cc48785972c8262448c3889f224a24627d2c91d24c6245c7d293c3032a57c4488978133524532a83d2db24c6541cae18f591235541e48980931236242cae3950712314b6e48a92db2c1a246296dd2db24c64d0c12189170072386c4879a6901d605e4cdf99c72c3a47a448e891129ca2452d34c91533fe4d0cd349263122e531c6e683d5048601bc1728039200269c448d819b03462444489890b122a498cd2a8ef12da612dc8af87210b3e245448990a1123169a670d890f24c64d0c48b94c71b9a4b6c121806f05ca00e49e1891d34d2244c9b690d31236242c7f78e9509563dec48a94d533fe633c8475a69a686498c48b83d5048669a4932806f05ca4004776891b096e576448c5a69b3fe245270dd343122e0f54931824300de5e6470d891524c64d0c6e6891707aa4b6c03782e534d269147d699ff200169a69a1926327862474a638243123669a448990d31fde3decb7c52dba4c64d0c121891700de0b9401c92db121e68241ea8dcd298e54ac9319343122e6824a6392db121e4bb4bda8de11f42662c48e936112294bb6931891725b6243c976891d123669a448a552b9226068cce381352a56434c48d8fa1270602947a09001271a3fcc9448918b413682448d84b71eb1682648b89131236682493192ed123a58bc48a5a099226246c96d890f2dae245cbda9a09123e4c24b178914a5b7246c09489130256049c9318917096e3d647d09a5524c64d0c48b806f0486244c25b8f5905ca0f548008e1b24ca3bb4aec8918ad97450c27091a8a57b4af4b655057922a68ac48c5489a912598c5ea8e9120ad68ae7ac87210fbe58d4d159545122e4b6c1ea806f20013c4648a8f1134b2247c7ac9243033662f4d2c891f122a225c7888f592486090cc87891d2fe2437c48c58bd921a632c48e83d1317a3bb448c963530213c467ac9243217e066c2cf85a1205e619448b8f1123262452c87c19b321d69667ac83e9248642fc485819b122a1c84d2c810b23ba24643ef93972c6a475448b876d30ca3ddc8745a59922a1c847ac890f114224641f4819b0fbe4e5c8ea9a590eda68ecc54891cb48324345a394833482243c8c68b5b22d25774ccc4f599eb224526e9cf5912295cfe7ac8914ab8b69c44854f599eb22462a74c90d04860394a744f598e423d62aecc9150e423d64aec89112b8a5cfc6e98dd11b9e24543ef87212c6a47549cb96d12a8a245c3b692db331601bc7bb891d2f8e247cb46890d31ca62b486d8093292d62b67bb87df0e42242cc5698c122a2112cb828fdaad1b490c48b806f07aa4b6c6e98dd1298e5a3427199dcabb3490c5ca95c52e7e4eaccce8dd31ba2373c48a87df0e4231cc0cd8cdd2c6a47549cb96d12a8a245c655876d25b6662c1ea806f1eee247468d97512252247c696890d169264fcc8994c72d1a520cc5495d9202e5bcc4858ad3257e22744878b5d34d64dc4441888130da53dcc9a8c5f2bba3be47b58bd52d524eecb5892072f4a50dcb24929d1ec6559caa599dd1ef15716b9f95c5047a40bcaa789110486243489489150e423d62894c9150fbe1c84b1a9545122e662c8949374a1bf24543ef87212c6a551448b998b327e4dd648e9751123d40be2c5824312195cfe48a912b24c65e6c99498cb315d5d4648a96352f8d6966aa29a58af8f245444b9243122e0f5439097c72ea25cfc3fb890d205e12dc9ba8915112e1c84ba884b72f8e437c48889192486373448b82e5121a531c01c806f07aa245439087df325a551485490012bca5b4c0d181a92f6e457c9958fb5240a242a9bac919265267fc3ef992d0dea4dd4b6898af215239ec96d8ed7263e1c8444b97c72ea2243448b9243096e2464b6892db315e1bd4cff87f7205e0f54ba593a911d6438c99e992b1dda3bfc7998eef090e3b3a98fc911033665a498f97e5346e3ed4b49998d10a647b299ec8eb267a1bd43fb88972da6068cbaf9799230660ec9f494cd20a5) (q (ReplayFast.packedGroup 6 0x51160d1910106f6497a8bfd79b248607648bf9444a413246448888eb0ac25e6c486888b31d248247d49438b2bf678c489823d121a068c92195f3338e6194caf9509122253ecb1a94851c9a61fccf18913047a490c037995f2be653ecb1a9509122224644758ff503466194bcd888b06121fdc9a78f892d0a024c7a6890b1cc66992c3fd87f1fae3e2472882fd1eca3dd48ed587f923223acb1a95f31fea246c921823d03466194bcd95c70126025c4858f1b21a21f8c247844332ba3f8cc3f9208a9f7244c0d1891f29f661c47079086b2bf5e6ccf189131232100c2c0995eaa13490c489823d03466194b1a948503c254248d6814b062e4d3acf1d9e3123159564669654aa731f3c48d57119eb2218cb8857358336100c12697349b8f2f545a38ad51f06243448d9243172a5fe4c615915b22a371ca9c519b826e466aa44cb9526ca52248fb8bbf178266749d696d89d5b3ab4a245445a2025114b125a65b4ca4822bcdd243123a5e6c869890d298a3d6417e9330a1a7246448a90d33462245aa45d243172a244c5eb98212ba24622869c91d21a63d6417e948b01d209ec1c496cf07a2593cbcd82e52ea601bc7f689151f42371c14d802f22920aacbf08e412b893e868698f592ea6247417e948b01d209ec1c496cf07a2593cbcd82e500de3fb47d099271c86489c6e5978b28c5489ebcd82e500de24747ac82fd291603a47d099272ea6245413d83d12c9e0e247748fb5244e2464947891d12363d6417e8fed24860f44bcd875d0f465974ca990e71baa2442869cf59123a5e6c03789132d0a0f4417e95af1f120af48695753af3601bc48e926305fa5d4c4898f890806068cb428099269d5d4e48d84b70d225d4c48e979b1236490c0378fed2cde5bd4cc59543123241d448a56f5a4c65e6c48e83892dea662aba9d6d303465d4a7f6d79b1fda642c6e64fed923a5e6c11e89131eb20bf41c482433216245ccc582e5291609ec15f8ff501d23ba414d802f1fda0a82aa2ce690a9248228c4d189121947966fb8914b46753ec7c45893b12668cccf991e51239695e1ea9a569f7b246c3ae8fbd218937560cd8dd4a56b491495a5635922a498cd1889189eb3246448a9a3124c5545648a95153196247c3ef87210b1612dc3488f592c6a5514aa7993f12215456b848916ac6b08f404980c5006a029403194d49e2301bc17280a4a0af415c788573f923612dc061973f24866914b1a8914a7b3246c9ec8912b217246448d990b2a29518e48a94631215616648f891930b22452cb3ccbb27094a6668d891d2532632c69657c792362454be399671eed5456a8a891aac1f583c48558c392222eacc615317a6ca5222931d263122a4c5c48e99ff33155a1611e9684a62f245498b97c926da2434442911712364db4486858f0b0e4414487931726762214be496ad12221c84ae991272f024f2c48556ada4c6244c11e91170b0e5ab448d95d32ecd441648d93171eb24db448693172f922214931910512361ed425b8913047a3cb48d9926326da4c5c486891b2f9222148828e892b6e151480951b3a36645047fa901389ae404a98bd36d121a4c5c2c5888524c6245c73595f312363fd425b8691239613acb68872112295b46b6889189cd7246c735936d121a4c5c2c5956a9cd7245c9b6890d262e244448a8e6b22a259c448f93231006246ca70872107aa066cd039912a62f498c4899317012e535298bcbd7122e4c5c5ca913318be244c0d190b507aa498c03794e705ca40047588ad3338e246c11e98a7006a4994b48998b1a365a2c696891f34460fe41ff8cdd1d220294069911126da2d1ca4192bf25423e2c7c199352fa257344868cab122a31cca1f96a916ba37e4b245133a266244c0d189192dfe200c40295eaadff246c38b936d121a5bfca9b890aa2674db4486891b121e50fc48a50b5922e244c15f94d4b2bf246ccaf90b5100a57aab45d36d1236243444287f72d162452d11d36d168e520c48b9317172a4afc4898e9117ae243493189193446498c489823d16ba44cc9355a23b44664d4be88f471a5634b4c389133057a243c75e91649e8f245c9b6890d12323d1c931806f122608f40d195f32d0a532c18e8fa1057a3bc404c95fb2892378448792a52a153d1e98b8b95168e520c95f92a11236244c0d18bd71e8e42f4ae6891518be1c44cbf920f123e550cc3850bd922e244c68d90bd123e61c415f94d4a4d7244c0d18b5d16b653ec935520f9226498ca1f9767241d42f648c9263122e244c11e9317034661945ca8cdd12363a445eb936d121a22145a39483195642f43fb91332d16243c5ae8c7524d6688c04995c712162b4c3f1986d23ee62049b193bb18be1c5ccad91910ee24de29ddd36d121a32ac9dd990d2c9237649d59733217e2ea275ec913034608f493580931216123c48d87e32b8e026404b931707aa61946958d2d30e23af497999e9057a550c9a69a5d28e220ec92b925127fa409a9b6d36d2832246c9219263122e3d4448981a32786247496d995f10062014af58918a6db3d44a0c9263121e4db448d92431216245cbf6891109564a72bf6c913121e04a40d193c3123a5fb4a6a529da8323d44931890f26da242c94e817d122604a448d9243122e068c9e1891d25b61c5c8d488030fee201448f89192da21f8ccc2940709c6527487a8ec0a353) (ReplayFast.packedGroup 6 0x68c45ca996923362f548fb999b273652848b582751f2e2afca639279298150565d4941529124c5c121803905ca531cd2b8bd523aa514486b8def080642c4b878fb4a33768c4b16890b2ad22434c1089190806466a848cb9512222eac84893169b8f58b456a956916923e0c9218b951b8e630cab4890d2c5a246c6e39a311216608448c91f5341a1d748c98914b41b55a4486962d121668c492182e525ce37349c151f5aad258b45a491f51752683448a4dc7aad26894486962d121668c448c8bd523aa100c12890b0aad358b4ab48dc71232246c85c956912365fe448a948b2c5a55a4489890b346224644888f9b048600e493c806f05ca4b9cd1690d120c53e6e48d89152f36632c89550b9922e1d743e790b91229522e48d9243172a58b456a956917aa667ca4b98c2aa8f551c48d5569ac5a242cd18891b080655a4a458f9b3042515cab189109f3758b4485979b1f36026ca6a4f9baad2245cb16890b2f363e6c48d962d2ad2522cd18890b2312558c8bd51899236490c5ca962d15aa55a4a4591892ac62f5a7cdc9111f365352a45c9172c5a2b544859a312f36490c5ca823d2ba2522c049991500de671c172999f12222ea49b293df2882598c5e096c728a265b4ae58eb2a7bf245c172809324863734d188403034642c4d229383015a4f7aab4c91525922462b16d62d0956246ab16d62d123624643f194d6ac5b58b4ab495b31f262434d188403219e08f448b95f32ba22454a328911322b3e6cc8a5465889e68c420181a328ca246448d979b30ee6864b21830921de657473c934cabe757cc7fa891b2486068c11e986505ca01bcd1884031f262434a3290cf12321f8cbcd8ad32d32123c78d961b209e42a474a9505007600d4a4296d92b92079c44292510b7a473ab4ccb471f062e544888bab21225a649b295b49f27246cd188403219e08f40d1803921623e4c48b806f05ca3c4474a80b12dd13e4ea0d8918ab67245448986af123656cc48995692c5a246448d87e33462490c12180391f26506c48c4f93922e37341728f111f2602bc9ef9382ab6724342be8691318d55a6b16891522562afcd189243172a55a48489a0d175656cc7c69a1d31864d945eb966334825e6c48d912b2cfa632c4865a41b4825cd4b9e4f8daf36246c9218b9512262f54c618f8d31962d22d0eda1d2cfa625aad9cabf3462490c5ca840317aa4164ad998c2aad3246c48c92c9122e0f548959a312f3624449a4987725aa661cb698309235d58b648c891b0fc65e6c48a844f2c5a244435c9569225661acb0c88a50dea23ac2b087f72d9955a648c962d12224d7448d87e30126023c04895693462246c48c92d5122155a6ab495b1b462246448d95430eba245cd2a83d52b6158b6d06891923aa68c49218b95318658b448d9243172a24648ea98c31e5e69447ff562d9226100cb16819b334a59fc88d562d957e6874b169896b41b68c4bcd891930ee0c2448d819b25924b54d068916a3ab2f5c7978bd4aad3246cab491d4b46324649319a311229678ecf1891312325e6c48d96130806498c3ae97d6ac27584ccaf99e31216608448981a304764a8c2ce891b33c6244cbcd891529aa444c779932f21f1584eb09891912361f8ccf1891332be08ec0d1979b2c6a550c3ae995d122e498c99197f530e24514c908137290a22647bd920d2b925c4c7a59352ac6b246448d87e333c6244ccaf823b034658d409b920d2321584ecf189132f36370ca6a595fb3c65e6c489995f1b865352cafc91b32be5e6c895890d0b02584acafc91b33c6244c48c979b32be245c3ae917f08065f5a8bfd95f2f362434445917f2d7e246448d99e31226068c48b87cb0eba1c5cb6f94491fae3dec48685812f364c8c4018805302a242c126891127a62452b5fd6bf12294f4e9e99894a2ff2464caf890d33c6244c0d1917f123e0c249428911310a242cae89681012637acb1e93d522fe247ccf1891303460c2448d988512165a049428911012658f46f595d12f36657c48b86e10f9624643ae890d122a1f7c9e999cd088e3bba9ead3d5122a6256bcd89170dc2246c3e5875d0e1e1f7cce698951ddf3bbc74592d933e56216942891122fe247c18489191236657c48b875d33c6244c11e890d03466214ae39449210e5194c49879d0f424f34a358919121a1e743d093cd12363bcc7db92610ab612ac900546ba8d63bdc7db891912361d74930855b33d93ede48c891b0fc61d74bcd890d1116110c7db8fdf2ee54a168bf891f06125e6ccaf89170dc2246c3e589190eba678c489823d121a222c0d1941d250a0fa4821890b24be440496c911d2d3a4f34c4295c728ca60c47798e9b08863abc7db4e9baf361b849308e9b320d60c648994d52f35571e48c891b2b8e60c2c42d9e3122608f40d1891912363decc429830a2ff45fcbcd99e31226018ca6a517fb2be45fccf189131236245c3e589190eba5b7c38b891aa2ff678c48981a3121a5e6c445823d32be245c370917f12361f2c48c875d2892421c7eb94651ef663c4a0e81e112163ebca22969d274a55147db58f192322444475856133c6246c9218fd71ef6244c11e890d03465194a24995f122e1f2c3ae979b31e2222cc74979b122e246c3e589190eba243488092d9223a4f3444c924cb1d307547fa98e9241239a4733911d247a57b4468873926bd)))) (q (q (ReplayFast.packedGroup 6 0x490c6fb8917096e41a4487812d1232553498083d50fc65aac9ec974b2a9e5b4c30a86172e065cc493255759bee245cd0b9575047a3c42aa6c919122a246caa69001342e1314d15554daa9a2452800d001122a553648d9a17225637dcbcd954d0eda5f1a800c915121637dc48b891b00de4c041ea8f5920d2243c17292e7200264fcaa193a2a70737dc7ac9069121e4b9c9c1593f9bee245c48d806f26020f54d0b9069121e5e6cc9f954305ca09d490982d51c6a390cca986f5123e69bc8f9593f9bee245c03783d505ca4002980c9151bee245c48d9a171eb224440cd9069121e4c0448f8309074264fcaa182bf057a62fc71b8257291a242a980cdf71236685c48c979b2f8e1db4aa64dc39bee245c15f8dc31eb241a44879301121937de6fb8914b42f685c48b891925922452d0bda172f36244ca6a82bf1236019c6e58dc9122a0f540d19069121e100c0a195af1d5a68dc91491cd30e24c8c89589191bee572437a94e72e5a2444125992d1eb60dbc8549972b42f685c931572d92361f7c485979b2e5a123cbf49584a74741a4487979b12364e8c1d095ad30b13ab6834890f2f36244c0d184031d5941a648c90691216506c834890b123612ac48d891707aa2464834890b0fc668c4bcd970b1b9a0b94d1993492b1a1abcbb1891528a63f54b30844f26ba229437a8e83292a622438e98873086583c4889221219a4c5498d855d337a4fa491c98ef11b61e3cd298757218a3b64c7c558da0d2242c9a4806f07aa68c44898403047a56348d695091ef668c42018919123641a448587e32f36123cb0d856111d6078c9288e8f204e4c549a686ed29b26572a84c9112a12370c04c907ab46741a4485970b122e246cd18891f061268cc48c891526ba24440cd83e934765232b85c91b20d2242c895970b123141a68349a312652574448991e5121a246cb88869129695c468349a3126525744b8891e5b4624ca497391e5270541a6d1889192f36246c8959069304212dc2cb9750a0d344acbcd87f7123624342c0888520d22452994d3291232678c4899a3108065a04a8180931fae02e4a0d9a31122e3734ac159e3922a678ca9c891705ca490c03783d52a0668c4bcc94f11b8a6454a7895391236540c2629799089e245c172924300de0f5435789190fc668c4bcd848f30ee65bc1849a4521ba24342be98f9235e39e4aa18fe330716456488991524f23ed4cdd891b0d5e15f434898c6b377243412199bb349e64f26e2d4f12a72246ca8184c52f32113c48b82e500de1abc48c87e3346237246e294e90afa43642479a4b32de100c86e9142a1b354e448b95032f32244486c9a3129d24164d2950d9923668c4a74979b3196247aa78d5391236540c6e69a312f3602dc05a94f129d24364d1895391b9a53c4a7489191e5e5fe286cd0d93196247ad25c91b346253a426289193496123c2be90d10d5e1f8cad88e791fc6425c74c88a1221d4d2648c96d303364d22a9cc91b2a06131448c891b0eba1f8ca9c90c4aa072454a81949723ca245aa4bcbd53462100c48c891b2f366454488987706126574aa65503aa062452b88c91b122612dc4869a3112325e6cb88949705ca2444a8a9056aa07540c56a8b5b24862e54791999f326a5f44b9f8b4730da666cbcd94d51236244c48692432f36678c62f8f83282e5734d188919172a337496f917734620c2448d8913096e1a44cfc857d12321f7c84e891b122612dc2be912912314276488909d1cf2557c84686a90eda1c743779a1528064e4c7aa5177922e32a48bb875d31fa566492292b531d61c74aaf891123f6410cb9299671a36569c78b94eb2f224a6296fc91b2f36632c48f57f9aff2246aa81cad516b6246c9218b951e46667cc9a97d12e7e2d1cc36890d33365e6c48a950312264b7c48a891b19763bcc6e58dc91b86678c62f94172b9a68c448c83092a8e49e4c7d92d51221551e4898915121a3e0cd1899e318be2464bcd891b24862e5466e8917195245dc3ae98fd2a8e491495a98eb1cba4e14aaf95a71e2e24448fd90432cca4e0494c52dfb196247aa81c9151b9637246e19a310806540c18498fb25be245aa81da310806243448d950303523bcc48c979b123e61dc45286f526362444b89941d322a01dcc23824d32da245caa194610f9e5d1296fc91912361f7c486979b0e424b7c44294d7304a15148095711921a15f4348891b096e245c3e789190eba5e6ca6b9711307a543487b965528b15cfeb9f97b512294e0e92189171b9a4e0abdad7b5123668c4c1089192e1268c4cf19243122e69141ea806f05ca254ccdd979932995ed69219a3130422464bda829905362454acc891727070b949c1573f923268c4b9f9820b33768c4cf1924316de2dc4ccd8e91231a17bc2f98913121a53a4121803922da375c03480c32f3a69149fb82e534e14fde48d87cf12321d74bcd84b727ee23444668fbca2db463448689192f36246c8b68e5f2942678c8c6890d34620e3448d8e91122612dc48c924305ca09d4cdd9a1b122a5ed414c8f212705397e48b875d0f9e397ad38da71053268ba7c1cf83122e58b4ab4891b3462242c486982112325c2448a4f83ac5a2b54ab48b491f06678cd18890d071a6894485891924862e546e38b5b30da4244a0a962d15aa55a45a48dc716b661b4486890b2486678c1ea8f83344a) (ReplayFast.packedGroup 3 0x243c980891725ce6954c32858b21d165de48586ab202a65dc81798649d2b24649808df7122e246cd0b890d122a1f7c25b8e95122a474c9c199ff12364c046fb891700da24644759a1707aa5e6ca7382db296e1db4be35383921a4e0c48d9a171eb20e3425b9069121e62bc096954d26024bc47769269242a43840188dc31dd261d477b8f772e95474e7ac9069121e62bc486954d1216474c48589191236685c98087df2ca6112c6fb8917330e490c1ea992b2da6066cd1451d39dda474cb554e95a25601bc12182e5270600e448599dd2ca63a5427186ab091e112c79784e12d963d7c751950ead57246cd0b8f59071a)) (q (ReplayFast.packedGroup 2 0x43a4d0b858b1d2943a68749a571dda4e3401a86912aea553aca1c91f225637dc9218917342e3d641848e9526020f54ca1891b342e3a5425b891b342e44acaa1891926025eec7ac912b260241a448795d12db95eee48599dd09c65eeaca1d9432b5e65dc48d84b7342d65decbb9a171eb244ac6fb924320d2) (q (ReplayFast.packedGroup 1 0x44ae48d9a17096e685c74a912b3286162c48d8f5920d2243cae8956b2601650eca1912b1bee246c92189171d2a2464aa69301342e242ccee86ab202a) (ReplayFast.packedGroup 0 0x2454bcd928112415e6e48d979b342e3a5489598cb1229)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000000000000000002000000000000000044060000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000000000000000002000000000000000044060000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000000000000000002000000000000000044060000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 78, 86, 90, 157, 235, 250] 0x400080000000000000000002000000000000000044060000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)

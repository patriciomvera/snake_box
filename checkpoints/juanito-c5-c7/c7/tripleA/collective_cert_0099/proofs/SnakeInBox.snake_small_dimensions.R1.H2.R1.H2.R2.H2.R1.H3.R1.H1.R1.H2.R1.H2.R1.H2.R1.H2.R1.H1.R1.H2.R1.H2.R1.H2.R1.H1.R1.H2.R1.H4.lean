import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x119882)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xca13424845) (leaf 0x108e0a412)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdd5b324a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x10a169) (leaf 0x13766727e)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc8589310)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11fe38270)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf35df258)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14d8ea)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xbbd70238)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe7dc8250)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14d69328a)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd45a1340)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x12c651278)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfc5f13e0)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x15222442809) (leaf 0x1857032aa)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 25 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 19 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xb65652c8)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x10d613266)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12789e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x14267d284)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xcf597242)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x126e46274)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf7de825a)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x176ee62a2)) (leaf 0xfe1dc1f837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11e80c)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x118e2a26c)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xeddd4254)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x157ea8290)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd8daa352)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130e5a4b2)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x102dfe260)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x2bb)) (leaf 0x1e23a4588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 1 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 47 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(start h 5 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x11a804)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x10ae0e41a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xdf5b736c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13be70280)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xcbd90240)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13a844)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xf55e33c4)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x14f8ee)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x11d88a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11562326a)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x15369f28e)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd65a5348)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13d84a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xff5f725e)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x158880)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb8d6a2d2)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10fe18268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1288a0)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1448d8)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd259d244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12964b494)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xfa5ed25c)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x17def42a6)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc458123c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11c63126e)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x14b8e6)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdb5af24a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x133e604be)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x105e04262)) (leaf 0x19231c43847)) (.fork (leaf 0x1a626c4b893) (leaf 0x1e23a4688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 2 4 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 21 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 5 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xb1d5c2b6)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xde5b524c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1408d0)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc9d8c240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x121e3c272)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf45e13c0)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x14e8ec)) (leaf 0x3205c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xbcd722e2)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11462126a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe8dca252)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x15069928c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd55a3344)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12d653278)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x12f8ae)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1578fe)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 13 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb7567236)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10e615266)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe35bf24e)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x145683286)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd0d9a244)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x128649490)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf8dea25a)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x17a6ed2a4)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc2d7e23c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11a62d26e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12b8a6)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14a8e4)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd9dac356)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13e8cc)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1318b2)) (leaf 0x1ae32463887)) (.fork (leaf 0x1422444788d) (leaf 0x1822fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 2 1 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 42 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 34 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb45612c0)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x10c611266)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xe05b9370)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x13f6774ec)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xcd593242)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x124e42482)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x150870)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbfd7823a)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x116e2626c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xec5d1254)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1546a1540)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd7da834e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12fe584ae)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1308b0)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x2b3)) (leaf 0x202384608a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 1 2 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(prev h 40 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 33 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 17 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 11 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(start h 1 (by decide))⟩,(cycle h [80, 96, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c808)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x111e1c268)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xe65c5250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14585a)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x123816)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x10815d) (leaf 0x12a64d498)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfb5ef3dc)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x15222443885) (leaf 0x181efc2a8)) (leaf 0xf21d434865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc6585308)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11de34466)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf1ddc256)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14c8e8)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xdc5b124a)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x134e624c2)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x132834)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1a62cc49883) (leaf 0x1c237c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 34 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 6 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb0d5a2b2)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10960b414)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12681c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13866927e)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x120890)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf216424819) (leaf 0x120e3a272)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf3de03be)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x1696cb29a)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xbc571238)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x113e2026a)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x129822)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1468dc)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd4da2342)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xfcdf23e2)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1887092ac)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 19 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 10 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x11b806)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10de14266)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe25bd24e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x143856)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x122894)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13b8c6)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf85e925a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x152874)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc1d7c23c)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1378be)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xeedd63aa)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x15b6af55c)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd95ab354)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13165b4b4)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x103e00260)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x2bf)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 48 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(start h 7 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb3d60234)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x107145) (leaf 0x1338b6)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdfdb836e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13e6754e8)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x121892)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x124641274)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xf5de43c6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1706d929e)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbed7623a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13683c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x12a824)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153ea053e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd75a7248)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12f65727a)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1005f925e)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x18ff182b0)) (leaf 0x1722d44c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 1 1 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 33 2 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 11 2 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb9d6c2d6)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x110e1a268)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xe5dc4250)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14968b288)) (leaf 0x2023fc7d87f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd2d9e244)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x129e4c496)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xfadee3da)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x1548f8)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xc4d82302)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11d633270)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1626bd296)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdbdb024a)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1346614c0)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x106e06262)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1a626c49883) (leaf 0x1e23b4688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 2 6 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 21 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 24 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb2d5e2ba)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xca13422805) (leaf 0x10a60d418)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xdedb636a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13ae6e280)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xcad8e240)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x122e3e272)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf4de23c2)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x16ced229c)) (leaf 0x420740c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbdd742e6)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114e2226a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe9dcc252)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14785e)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd5da4346)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12de54278)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xfe5f525e)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x18c7112ae)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xb8569236)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x134838)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xe45c124e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x146685286)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xd1d9c244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x128e4a492)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf95eb3d4)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x153876)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc3d8023c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf05d9256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x15eeb6294)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12589a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13365f4bc)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x105603262)) (leaf 0x1ce32463887)) (.fork (leaf 0x1a626c4a893) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 5 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb55632c4)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10ce12266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe0dba372)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1428d4)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xce595242)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x125e44274)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xf75e725a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x173ee02a0)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc0d7a2f2)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xba15429845) (leaf 0x117e2826c)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xecdd23a2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x156ea6290)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd85a9350)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1306594b0)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x101dfc260)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x2b7)) (leaf 0x1722d4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 1 4 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 47 5 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 11 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(start h 3 (by decide))⟩,(cycle h [82, 84, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xbad6e238)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1358ba)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xe75c7250)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14c69128a)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd3da0246)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13c8c8)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfbdf03de)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1558fa)) (leaf 0x1021fc3c877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc758730c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11ee36270)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf25dd3b8)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x165ec4298)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xdcdb224a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x13f8ce)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x108609264)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x13a2644a893) (leaf 0x2023fc788ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [59, 60, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 18 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 25 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb0559232)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x10960b264)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x137e6827e)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x120810)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x139842)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf3de0258)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x168eca29a)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xbbd702de)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11361f43c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xe7dc838e)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14685c)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd4da2246)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x10915f) (leaf 0x12c6514a0)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xfcdf225c)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x1568fc)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 35 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb6d662ca)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10d613424)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe1dbc24e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x142e7e284)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x122814)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13b846)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf7de83ce)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1776e72a2)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11e88c)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x13783e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xee5d5254)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15aeae55a)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd95ab248)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13165b27a)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1035ff260)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x2bd)) (leaf 0x1e23b4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 14 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 41 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 48 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(start h 6 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x11a884)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x105145) (leaf 0x133836)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xdfdb824c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13be704de)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x121812)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13a8c4)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xf5de4258)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x16fed829e)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbe57523a)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x115623444)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xeb5cf252)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x153ea028e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x124898)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13d8ca)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xffdf825e)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x158900)) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb956b2d4)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110619268)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe55c3250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x148e8a288)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd259d338)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x129e4c276)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xfadee25c)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x17e6f52a6)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc4581300)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1388c0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf0dda3b2)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x161ebc296)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdb5af35c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13466127c)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x106605262)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1c2374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 2 5 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xb255d2b8)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xdedb624c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13a66d280)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xca58d240)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x12263d272)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf4de2258)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x16c6d129c)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xbd5732e4)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x114621440)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe95cb252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x150e9a28c)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd5da4246)) (leaf 0x1d22e4548a7)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12d6534a4)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfddf425e)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x18bf102ae)) (leaf 0x1722a44c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 22 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [68, 76, 84, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb7d68236)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10e615428)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe3dc024e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x145e84286)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd159b244)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128e4a276)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf8dea3d2)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x17aeee2a4)) (leaf 0xfa1b42e84d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xc357f2fc)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11ae2e26e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xefdd8256)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x15e6b5294)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12581a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13365f27c)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x104e02262)) (leaf 0x1ae32463847)) (.fork (leaf 0x1a625c4a893) (leaf 0x1fe3ec5f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 18 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 24 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xb4d622c2)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xce12423807) (leaf 0x10c611420)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xe0dba24c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x10616d) (leaf 0x142854)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xcdd94242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x125643274)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xf6de625a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1736df2a0)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc057923a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11762726c)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xecdd2254)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x148860)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13065927a)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1015fb260)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x2b5)) (leaf 0x1622b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 1 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(start h 2 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11c888)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13583a)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xe6dc6250)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1458da)) (leaf 0x1fe3bc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x123896)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13c848)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfbdf025c)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x15587a)) (leaf 0x1021f43c875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc6d8630a)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11e635270)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf1ddc3b6)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1656c3298)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xdc5b1360)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13f84e)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1328b4)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x2023fc708df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 6 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 18 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb155b2b4)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xca12422805) (leaf 0x109e0c264)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x140850)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc958b240)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12163b272)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf45e1258)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14e86c)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xbc5712e0)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x113e2043e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1298a2)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14fe9828c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd55a3246)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x12ce524a2)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12f82e)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x15226444809) (leaf 0x188f0a2ac)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 7 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x11b886)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10de14426)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe2dbe24e)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1438d6)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xd0599244)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x128649276)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf85e93d0)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x1528f4)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc257d23c)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x119e2c26e)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x12b826)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14a864)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd9dac248)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13e84c)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x131832)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x63e)) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 5 2 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(finish h)⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb4561234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10be10266)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xe05b924c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13ee764ea)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xccd92242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124e42274)) (leaf 0x2023846f8dd))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1706d95b0)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbf57723a)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11662526c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1546a128e)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd7da8248)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12fe5827a)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x130830)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x18ff1862e)) (leaf 0x1c23745089d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xba56d2d8)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11161b268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xe5dc4386)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x149e8c288)) (leaf 0x2023fc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd2d9e33a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x12a64d276)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfb5ef25c)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x1816fb2a8)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc5d84306)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11de34270)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf15db3b4)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c868)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdbdb035e)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x134e6227c)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x107607262)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1a62cc4d893) (leaf 0x2023c4708d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 2 7 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 6 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 18 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 24 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xb355f2bc)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xdf5b724c)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f280)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xcb58f240)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12363f272)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf55e3258)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x14f86e)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x11d80a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114e22442)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xea5cd252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1478de)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd65a5246)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12de544a6)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfedf625e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x18c711620)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb85692d0)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10f617268)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x128820)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x144858)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd1d9c336)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12964b276)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12e82c)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1538f6)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc3d802fe)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11be3026e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf05d93b0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14b866)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdadae24a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x133e6027c)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x105603404)) (leaf 0x1ce32463847)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1c2364688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 2 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 27 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 24 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb5d642c6)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ce12422)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x12781e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x141e7c284)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xced96242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x126645274)) (leaf 0x2023846e861))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf75e73cc)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x151872)) (leaf 0x15a2ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc157b2f4)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11862926c)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xed5d3254)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1576a7290)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd8daa248)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xea19431825) (leaf 0x130e5a27a)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1025fd260)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x2b9)) (leaf 0x1722dc548a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 1 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 41 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 47 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 23 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(start h 4 (by decide))⟩,(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xbb56f238)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x112e1e26a)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe75c738c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14ce9228a)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd45a1246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12be50278)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfc5f125c)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x184f022aa)) (leaf 0x1021fc3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc7d8830e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f637270)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12c828)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14d86a)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdcdb2362)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x104169) (leaf 0x136e6627e)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x108e0a264)) (leaf 0x1b633c668cb)) (.fork (leaf 0x16a2644a893) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 21 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 38 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35be498892f120a1e644834d6d9ab6357c6978bed126224bc47e88ff11d623b446f88c91aca21a443d888b113622ac45188a50186113c3a14d6591da23ac498892f10c2218c06284510e8535a66988d69125934c648f8d31124135a66b48d631ace246c48e8905120e359445688cd17d623f46b5c8eb0f2e23b25f5cbeb11c53596483890511461e444524d679ac6359c4594d639ac62fb444e4d639ac634bc4464d639abe358c43e4d699ab635a26afcd5b1abe21aa6adcd5b1ab2215a6adcd5b1ac2355c4208843107220ec415881710221dc44094d699ad2357c6b18d6717da34bc4818beb11c6240447688eb10d621f4446889d1166233445688af1146229444d888b10f621a44308863018e11543a14beb9ace356c6ac8d5f1ac634bc5f68c7f17d6357445888411196215c472886b118e21f4456888d1139359e6b38bed113d359e6b38d2f111d359e6b18d6710fd358e6af8d6310dd357e6af8d5910b1357e6ad8d5f108d356e6b08d5b105935864128d2b104d35766ae88d29ad335a45f68d2f1ace358c6ac8d5f11ce23a44698c7f11962fac458889f111e21fc4378859108a357641c877b10752fae46988a30f1e229263fc8d311721e4c45d4d699ad2358c6b38bed1a5e35646ad88cf11a222e445d8c7f10b221bc43f888f113e22c445988a3113a223443e886b10ae2fac4168841012e20e25f5c82517d6209a63fcd5f1ab62114423883b105a31fc4134d699ad22fb46978d671ac635646af8d5b1aae22d445b88a3113e223c43f886d10de218442c8845108e20e441780191022205a6b1cd591ac6216a6acc84f1a5a21426b4cbed1ad222825f6c8931a6e22526b4cd2f1ad22242697c8831a5e22126b4cd671ad222026b3cd671ac621c4439886110b6213c5f688509ad335a46b388749ad335a46ac885e9ad335a46ae884c9ad335a46b088369ad335a46b288229ad32f945f1880e9acf35646b1885c9ab335746ac884a9abb35846ae88349ac335946b088209acb2f8c5f0880c9ac735646af88489ab335746ac88329abb35846ae881e9ac32f845ef880a9abf35646ad88309ab335746ac881c9abb2f7c5ee88089ab735646ab881a9ab32f745ed88069aaf2f6c5ec88049aa7354c5d14d559742354e3aa8b9e9a8f351c5474d519a8e2a326a7cd47151535366a38a889a97351c5434d49950a351e3a68a829a8b00243db800a9a8700243da800a9a8300243d9800a9a7f00143d880069a7b00143d780069a7700143d680069a7300243cd800a9a6f00143c580069a6b00043c380029a6700043c280029a6300043c180029a5f00043c080029a5b00043be80029a5700043bb80029a531d5c3a787669a4f1d543a687649a4b1d3c3ab87629a471d343aa87609a431bcc0054d1f8de2002a68ec6ef0015346e376800a9a331bac0054d178dd2002a68ac6e70015344e372800a9a231b8c0054d0f8d9e002a686c6cd0015342e365800a9a131b240054d078d8e002a682c6c30015340e360800a9a031afc0054cff8d7a002a67ec6bb001533ee00586b9001133e600586b7001133de00586b5001133d600586b3001133ce00586b1001133c600586af001133be335800699db19a40034ceb8cce001a674c665000d339e331800699cb19840034ce38ca6001a670c651000d337e327800699bb19340034cdb8c96001a66cc649000d335e323800699ab19140034cd38c86001a668c63f000d333e31e8006999b18ec0034ccb8c72001a664c637000d331e00386350009331600386330009330e003863100093306003862f000932fe003862d000932f6003862b000932ee30b8002997318540014cb78c26000a65ac611000532ce28a80029963144c0014caf8a22000a656c50f000532ae24a800a9953124c0054ca78922002a652c47b0005328e23c8002994311dc0014c9f87f2001a64ec3f7000d326e1fa800699330fcc0034c9787e2001a64ac3ef000d324e1f6800699230fac0034c8f87d2000a646c3e70005322e1e7800299130f340014c878796000a642c3b70005320e1da800299030ecc0014c7f8762000a63ec30b001131ee184800898f30c1c0044c77860a002263ac303001131ce178800898e30bbc0044c6f85da0022636c2eb001131ae174800898d30b9c0044c6785ca0022632c2e30011318e16f800898c30b740044c5f85b6002262ec2d90011316e16b800898b30b540044c5780120b4c0054c5580120b440054c5380120b3c0054c5180120b340054c4f80120b2c0054c4d80120b240054c4b85360012624c2990009311e14b8004988b0a540024c4385260012620c291000930fe1478004987b0a340024c3b84de001261cc26d000930de1358004986b09a40024c3384ce0012618c263000930be1308004985b097c0024c2b84ba0012614c25b0009309e12c8004984b001412b80069847001412a8006984300141298006983f00141288006983b092c0004c1b82ea000260cc1730001305e0b88000982b03dc0044c1381ea0022608c0f30011303e0788008981b03bc0044c0b81da0022604c0eb0011301e0748008980b039c0044c0380c20012600c05f00092ffe02e800497fb016c0024bfb80b200125fcc05700092fde02a800497eb014c0024bf380a200025f8c001009e000a5f7c03d00012fb601d800097d700a40004be9804e) (q (ReplayFast.packedGroup 6 0x1d4a78fc7270fe21c8a78ec2830eb1360e3a285811b053c6e0988d269e3311d43a14f1784fe348a78ac7590116020c691832904fe0d5a789c327040e38b2774c703062e3ba438f4f1180ca3c3e03b8d229e1b0ca41a84f0b84821d4a784c0d30e853c1e106801c9e0b080c3a84c2f985e310c5fb8d229e071d1c77e8537031e1d22780cecb1d420e6a77fc0ab0eda02ba77ec1bb0e8d3bee1ab87b906a53be63708ef786a61d6277ac74717f22fd40dd4ef3893e140a778c52b0a623bbe0e987489c27384c3ad4eed9ada011c74a87529dd70ad415482b10d463ba631087529dcf0ef426c4ee585520dd2771c32d0eb13b860f0833d07313b7e32c86551a493b763a184730f8e11c276dc0cb0e853b6603880631a453b5e3a3852b0b5e15c276ac3a90eb53b4e11187509da31d0c23987cf08e93b3e1d481f29d9b0c5c1bc4ecb8e1e1c1c6944ec98d461a9433a86871a493b1e195832d0aa13b160dc87469d871d6c18b8e929d8316ac25c857499131d243a1843f08e232242c94ebf887210fc3af4ebd83be07ea75dc7431caa349421d84729c0b12d47024eb987a20f5c3af4eb78eb60cac1bd4eb58e961cfc29085c49d67122c24381f89d631a8c3fd86aa9d5f35dc03a855a9d5b1d6c195837c9d571d041ee85d1075d3aa63ad83a106c23a9e1be87ab06f53a961d08ea383be07e2750c7130e1a34a274fc74703d23a2a74ec74908aa13d42c94e99820a3a6274dc1e303be395c29587489d33041c08587411d2f10442a84e958e0214842814de78e8e379c2b84e938eb60a7c72f4e918822129c2ad4e8f8eb605b41be4e8d85121d42745c1b70e8d3a2625c851709c13a1e3a087731d053a161bf875a9d07007c3a04d9f8ea61d442e98d9e9cf339e45944e779cee2dca740ce79165539fe73c8b2c9cfb39dc5ba4e7b8e8619c422084709cf32c9469e8b269cef2dbc6a18b709ceb1d1c0f081b69ce71d6c1b4837a9ce33954692852f0ab538862778e209cdf1d0c3a98677184e0ada732c74703c23992736c1e10e8e07840ef81e30e9214ac2b74e319c622cf2735ce31167d39a67188b409ccf16742d287471ccb0cf40db4e6383461d12730c74308da11c46688c931a49397e1af83789cbb122c24180b09cb735041704e598e86111433984709caf165c3a44e558806105c6924e53837e1d1a728c67b0eb60acc3a94e4f9a760ca41324e4d8a06142c68a8e209c971d1419581a29c9308a43a84e47888603043a44e458e9612042e24e4386ea1d6a720c36106f138fe224844d1a4938f6281850b1a2a1c146944e3b844e1d4271cc27d04ea348a71bc37b0eb538d61bb875a9b371d243a385391b3538ce26081290e8d34b6696800f007d38c659c8d3f167538be24785850b8938b617b82e09c571d2c07181f29c531d0403a81130035389e3458d249c4b19cc33c8d249c4732ec3af4e2189d234a270fc52b0e92077c6c54e1d9aee10342048e1b8196386602287409c2f14ac2ac4e158eb630bc709c32906e938466378d269c1f00cc1e087409c1b337c705cc911a49382666f8d249c0f19fc6924de79bce381625f8d289c0719fc33886a89c030d841bd4dff856a0ac4351861d0ea537f636f86230e3d37ee1e284d89bf30acc1ba4df785520a9c3a183e30ea537d6256849b1a5137ce141828b0d4937c625184971a5137be0a4814d1a4d37b66bb806f0aa937ae6a18d269bd306943a24de78e8e12d429685709bcb09cc3a84de38e96036c2e24de181ba037c6efc5c50e95377611587509bb72f5c5f34dd997aa2f9a69acd351609375e69a8b029bab34d45804dd39a6a2bfa699cd3313a9374669989d29b9f34cc4e84dcd9a66273a6e5cd331399372669989ca9ad335a44b24d659aca25426e3cd65129d37166b2894c9b8735944a54dc19aca2522698cd31125536fe69889289b7b34c44934dbb9a6224926dccd311245359e6b389189b6f359c48b4d639ac623ea6dacd6311f1357e6af88c49b67357c4614d799af222a26d8cd79114d2fb65f688989b5f2fb444b4d2f9a5e22226d6cd2f110d356e6ad88789ae735cc4334dab9ae621926accd5910a936a66ac88529ac335844154da79ac220a26abcd57103136966ab88169b472f644014da18eae1cba6cfc74d042136763aa81989b371d540cb4ccd999a19bc6924d998d461a9466687f91a49365e0d487449b2b172c3a54d93877a0f1c6c8c0250e81363e2958d891b1b0cf43a34d8b8e920d840a4819503a9362629585371b0f06f43a34d858e8a360e24f85509b0307e43a54d7f8e9e1d043a9820f0bbd35f625b84c31a5135ee3a886210c521d4c101822297d71884380871e9a6b2bec69a8afc9a67271c69989c89acf358c47f8d6717d535d6046808f0e8e348c2108d3b1a49358e6af8d631ae9359e6b18d671199357e6bc8d5f1155358e6af8d63115d35e645188a51aef01cc3a1841500f21d026bac8c911be238463f88c29abf357c5f6889a9abf357c697888a9abf356c6af887a9ab735cc6ad88689ae721844318d6d9ada0f943a14d6d80920f843a04d699aca35a44a94d65928a34e44a34d699ad2359c6b18941125e35c46b288e31196233445c88ad012a228a6b2cd311ad2356c6af8d2f1ac62fb44a08d71128624ac6b7891711fa3594434887b1ada222c44d88ae9ae324c4497879511a5) (ReplayFast.packedGroup 6 0x3a1e7438d90a1ab07443a450d3839e1d22868c59b0e91433e2e4874aa19b171c3a550cb8b261d22864c5950e91431e1228752a18b08943a850c386a21d62860c4730e8542fe00e8740a17b16643a450bb8ad61d1a85cc5730e8d42de2b88746a16b15b43a350b38ab21d12858c5570e8942be2378742a15b34fc33650ab9a6e0fea6bac0851ae942a62fc8750a14f18343a950a58c1e1d4a851c5fd0ea142866a086c4a13f07d43a5509d83f61d2a84dc3550eb142661ac8758a12f07cc3a5509583f21d2a849c37d0eb542462388742a11f11b43a1508d819e1d0a845c5530e8942262a88744a10f03443a1508584861d4a841cd3b04c942061238752a0ff03343a1507d80461d0283dc01b0e8141e62fb8750a0ef17ec3a850758bea1d42686cd1b1a1941ce0c185390e8d41c662f8d269e5f1d0c1588f2ea0df18243a9506d80ea41ae01880a89e57147439e8fe71e561bfc76550698db61b5469450679c1e0efc7998740a0cb020c0458d229fcf1cf438f8fe70e45418e69d8640a0c330f46228f56a0bf188c36e871ea0bb1d641d18feb867a4002686cd0d1fd5416e2bc8e0509c141663a284090b06361282bc4ef0df2143282ac52b1e0535866b0883e9f973f2c4ed50539f962772828cfcb13bd413e5168a30a09b28b4519504b945a28ba824ca5514b1411e52a8a5aa08b295452b4fc99f9229a2821cfc914d541067e48a669f8f3f1c58f4fc59f8a2d1a7e1cfc316d53f067e08b7a9f7f3efc5c14f939f262ea27d0cfa117613ef67de8bbea07f3f2c4f0503d9f96278a81dca2d146940e65168a36a06f28b451c503594aa2972819ca5514bd40c652a8a60a05f3f24536502d9f9229ba815cfc7164140a67e38b22a04f3f145a450259f8a2d2a811cfc316d940867e08b7ca03f3efc5c2501d9f96279280dcfc914e140667de8bc09acb35944b150179f262eaa80acfa1176535a66b4897c9bf7160c6fd501389e613ac694501181f6043c693500f987630d4057500d867e1d62805c31d063e349a804cf4f03a5401e32e86e11ff540166bb8411015200bc3a05003894e1d02800c3570eb13ffe1df83c90e823ff603680a89ff70d443ac4ff98a4a136264ac7450ab232542a84ff780fe348a7afc7431ada0f7c7af4fd98e8a35dc2038fd903453fd628e871e9fe7138470281e10e8d3c8e6b683db1e461d027f8c07b1a453fbe3538fed88da11c46748e549fd732a46944fdb8e8a3b2c7ed8fe98a5a156a7f3c6d91d953f961b087489933325c64c8e569fc712841ed85029fc301bc0544e4b9c9630246f44fdf8a56156a6abc0671aad3c8e3108f2304061d4a7eec43b088234927edc4a909323b2a7eac1851fa93f6608987409faf14a429281fa9fab03fc7a94fd38eb20bec1a84fd1894a127c7314fcf845a08cc3ae4fcd86be0e626dbc74100361da40104d679bfa1d426d2c4e90a11355e07f8d71831206aa698c11303553566243848b03e535ce05e8d229adf38142b84d5d9aba236a6b4cd691acb35946b78d5f1af22fb46978d5b1ae635646b0883f107234c449e892f1b66026445c4d6f9ade358c698893d1ae2236a6b7cd31127e36fc49e8d6f122535766ae8c7f1b6623726aecd5d1ac220fc6ac8d731ab634bc5f68d7918fe22fa6b0cd611aae368c40087ff1b4a20443b588129a6334c46b38db511da23ac6db89050f2e241a7e5c9d90a3e275a7e4ca651e6e298a7e3cb1b1a762c727e2c75b1f8a1d0c5a182b516893f165a28e5116853f0e5b38d4116d13f065bc86e116ed3efe5bf8d4517013ef63ad8bbd06c62eea7c9cf930eb53e867d087589f7705f40d24fb99dc60dd27dbc3bf094e13627daca910ba62a4a7d9caa3154a17c42f2875e9f63021c044875c9f5f127c26c4fad88ba117c7b04fab8ade1d1a7d4c49f0a06146c28f81f70e953e9e28d8ef29f2b1d242ce8f949f4b34fc6924fa38a62063c3a34fa1975a0cfc5d74f9f893e156a7cec55b0e893e6e5e48bcc9f330cf41ac4f979d361d1a7cac52b1cad3a660828e990e893e4e5d28ee3174d3e460ea87489f1f30046914f8d84361d727c5c5570ab235dc3e48e1a9f13047c0928d269f0f0c4c6934f858e8a068c6cb83371f0706046914f819a6e34927bfc3ad0eb13df604082649ef7259c26089689ef312f43af4f778dc21c9a7bac2a70eb53dce1d787409bbb08943b78ddc9ee335646b94f638e8601147b14f6f952217745494f6d8ba21d027b5c7430e923d3c06881d103ae0da45fc8d229ed31d0c76d80cf00fe3d3a7b3c419083634927b2c0471ec701f476d4f618c161d4a7afcedb00fa1d0279ac74300d202dc0684f399e723cd27aec75b053a0dd27adc73f1eb3188c3514f578ea6090c3b982489eab148c29081fa9ea7069c3a24e97894e3a5a787cf0f011602aa7a8c74500ce37a27a7c0b50172348a7a6c7010c421c8a7a5c74903a230040ea4f49824204746934f478a0e140c68d8df49e8b1c0c7a1c3790eb53c3e77f80a90f123c3a7a0c33d06a53cfe0be818f0ab53cf63a2817d034d3cee30086050ebd3ce60f385a50e913cde0f181e90e963cd62d487469e67020c03280b09e6302fc7238d2299a71a9c66986a29e5f1d0c066878d019d3cb6017806501593cae39487e30e413ca6381851d0e3d3c9e3a3818f03793c9637b8d289e4718843148f21847e))) (q (ReplayFast.packedGroup 6 0x103470c8742a233279c7d189e8a22f2e447508b8e9fcb16847f2511592d2048c4b34f8d842e3e32703c6871c0d444e04980911a4544467198f1a9b5714246d28daaa21f23b405d88eaa21b2a9410e8aa2a2173bf46398e529c131aa43f986a4a1e743cc3934c97992e3822884cf491d15441e70284daa20b1be42778506a207303c70851019ebe140a87fc6dd1bf543f61a08ef6a1f71bd469450f79ada013402290f6a1f334a429984e9217943de7b985d10ea543d61ef8e94a1e71fd439050f1862243be1068e5aa1db187c3a950eb8df213bc2834dab89de34a2697cab5156234bc5648ac515be2b6c81e901d161e2c346d58dc916be408a874c3431ded33962ce8fe4999341bc8538cc919ca3492873c0350e8143961a190009ab71a9466e8d989f270a1c3ac4c8b8ea61c94852906f191632dc1ec875e9f7f2afc56c5021957e2b52826ca97154d352654b8aaca037406c6a45041a0823522735ce6b209939a64ff904ca09727fc8254e779cee27b27e5cfcb13d93f067e0899c9c63260c4ce4fc99306268a6d6c95b12d937064ad89729b7336e46e04d4b9a9636b47e4901ba03638c4735ce6b1cd239de73b8e7d9cfa3f066e18fc09f173e2c3a14dc39b8640827f7ccd31fdd370e6e18fbf1aba3e4a6b0cd611ab536ce6b08db29abf35846af4da99ac236a26a5cd611a9536b66b08dac9f9335847e4501b9ac2406a718cd611c6139ae6b08e6a9cd335847344e779ac239da73ecd611cf93f066b08fc0a04335848104dc39ac2370a7dfcd611f7d3e4e6b08f929ee335847b850179ac2405a6aecd611ab9438e38a85e0a1c30b1416150df864a08526d1c3450425358e1b6819a9abf357c6b14da99abe23d26d9cdb31b513dc67b888f0a02f405c4784d5b9ab623c26d4cd5b11ed35766ad8d5ca03340645e34d53972e354a6bccb951aa5408e8118b8ca05340a46bc5051a0a235e26d5d02916ad34d65728d34a07f2b9481f4d2f95c640fa6d7cab915992fb655b8acca0632ae45674d479a8e2a8281bd037206139e673c9030a08740dc8214db19cf2410a829c9f7141d407e4fb8a109a6726b46994fc5935a3f126b4cd69132936fe6b489929b6b36d46df4d639ac6407a7b8cf7111ad356e6ad88d6a02f356c80b4da79026369a80ac81320293f0e7e18b8aa05740ac8294d79a0562d626e4d02b16a53f1e7e38b50a0a73f1c5aa4d5b9ab622fa6afcd5b1abd3dc66ad8f70a0332ee480c4fbd976e3ef26a9cb9d1aa535565cd8d54a0472d848115029962640a2828cb11205134d657c8d34a07f2bdc69a4dd795ea375a81ecaf31bad37565788dd4a03b2bbc6ea4dd395da374a822caeb1ba5352e6a58aa89b5b36b454c4d4b9b5a2a526a3ca811a8d354653f8d509a9f29f46a74d4d94f635327e4cfc91a95352653b8d4a9b5b36b46a44fc99b5a29e2818ca532061410e5289030a067293c819502f949a40ca81aca4b206940b65249034a08f291c8235049948a411a80dd01b2091410652090489b5b36b4820501b9b5a290a81bca2b206d39e65149036a073289c81c4e81944a40e281dca23207539fe510903aa09b287c826504f943a4132718ce31209d412e50c904e9b5b36b48254e31943636b66d689fc9cd728046d6cdad13d539a66d689ee9a67270c6994fc5938a34ca6e8c9c11ba1409e4df8dd09b9f26f46e750259376373a6e6c9b91b99372e4db8dcc9cef39dc6e54fcb9366372a6d6cdad1f9539de4da8dad9b5a266a73ec99f1b5b36b44c04fc1930a36b66d6896aa04325bc6d6cdad12b1370e6d6895c9b8f24ec6e34dc5927237127dfcfbf1b85370649a8dc29b5b36b46e04fbf9b5a24da6dfc9151b7d407e4898dbe9b7b24446de4dbb921e36f27c9cf931b7536e64858dba9b5b36b46dc4f93921a36b66d688ee9abb36b44794d5f9abe35726d9cdb31ab936b66d688d4a02f23646d6cdad11793dc66d688c09ac335847b84dd997a237627d0cbd31bb1369e3ff8da6a02b20046d34d539aa640526aacd551f41354e6a990169aab35547c95023a046407a7e1cfc31f7d408e81190209f873f0c7e05023a04639f27e1cfc31ced408e5b290229f872d8c7e15029a0524092815d02b204d3f1e7e38fc4a05340a4734502ba05639aa7e3cfc71c6140a68148b36a05740ac59a4fc79f8e2cca814d0291cfd40ae8158e809f8f3f1c73c5029963240a2815cb1720553f1e58a8fc69a9329d46a45031a062406a819d033205940d681a902ea08f411c8215049a0923f22820d041147e4112825ca17209534ce699901c9ba3374481e4dcf9b9e40fa6e6cdcd20a1372e6e590529f973f2c4d88dc89b8324cc6e04db9921236e26adcd5b1af136b66d68db09ab7356c5f64dad9b5a36ba6adcd5b1a5d36b66d688771b5620f46d44da79b4e368c40a50dd8cba1d4286dc27f0e8e419413b8d2303020d2c77e50d99aee02a2764cee30eb5376e5e78ddb17962f246ec8bd30f822f427c5cf8b0e893fbe7f787429ce339c43a24e039c063b226ffc2a91bfd419e1e290669efb34ec7be4f5f87c63d7a7ecc4091fb1401620490049fff0f147ff4f139a823c4a772cee50eb53bb60228eec9d2f3a5c3a24e919d221d12767cecf0e953af675e874a9c5b35047164e2f9c5e1d2a70bce170e8935ee3118d7aa1af1b8417e4efb9df61d62752cea50e95) (q (ReplayFast.packedGroup 6 0x3f126b0d1cb1ac136ce8e58db29ee3472c7b85017a396405a6aed1cb1ab9370692c8dc09abf357c6e34da9a39636a2828d25d20a139ae92c91cb1cd540a692e90289b5b49646d65023a4b6408a7e1d25b1f85372692e8dc89f8f49747e34fc1a39649647e0501ba396496480d4e77a396496473b5281a4b2257a93fd25912c135966b2897aa46348c43a24c0b981641f2910c4a724413a463a285790a563a4293ec75307ba457293dc28721b949e61998758a4ef35dc2088e62a4eb122c2438ecea4e7148c2844ee39dc60d8c71b521b8ea2174490d52719c1e00bc26d4ed79e6e3b5c85c8e5719c63f72937c7431fba4302936c61d0d55494e929875aa4d713b4273875ea4d3011c1588edaa43f35b41ef921f1db5384630185ff0ebd31ee63d8e10a4cf1d141958f52a4cb1044253855ca1931d2486487e72195498e8e68740a4c308242e98750a4bf35ac8494db5872a0e5c6338d6b86ba349a6b4c0f90212349a810d1d3204149163ac8fd304f64912839c18720e61d226dfcd651b7e25fc6b489670f3a25a26afd1cb1abe241c4828d6b1b69474e57391d315d14976597925d0ea23e4c598525d965e1974598525b97121c0c5c34d659aca49664aa84a512ad472e41d91cb0ea20f2441c51cb907600e441c4d6992f235a26dacda91b6945068a091cb0ea1469e6b691a6a4af0ef425084d8a4ab09fc198905ca4a70cac72152518f4e4262927c17f1a4d48f60c0923ca22722e488988baa49b1d6c1b19092a497341c69452498df248fc3a95247820606aa789c1191e2549161398d22a4872a441048a92a01340243a451978dc2465a920c285218548fe3ad82b11c8548f60418efca477054c3a452398b3a173291bc7590dc21b548cbd197218548d605480b1186e2ffc69152339c623f2a918c07d1cc548be1188f0aa45b2fec77e522b8e8248a6101907a9afb35f42704c9f891e1a8a64dcc9b193e395a912d2250e91489e3ac900f04ee3bda912ce212179488e13b8d22a31b138426c8e051c1e46343a351db8dba465c8ed5221894a398a90fc2b10ea548768a780b10ea2383c3119074a4370efc83a5219840a1d4290bc2a3055e419290ac5050fb6141a909c2851fa548461ed84ab0a05483e66e8e6ca38b0be48e2520d8a5e422a74cc7450216470474c520b8d4e1fbc35452098206365a8d9d1b309c1324e8478c932121481e84587dd216148163a18fe32402480e0b18e62a4031d0c1ed8411211d47fe6658cd91fb947f6805839aa2b71d1c15f82bd22b5379e2bc852b1bcd43f617990fca3f70bcc19c8ef6a28b1d240c59144a3f3127c8da51f78dc23fea8fac14d1f2144be18a912ea3e72a943d28aa2a3e32a441078a92a3df3f7485751eda09641028f5c0750226398a89bd1371cc547a670783bf226e02a28f3c74b074647960f09094a3c7076c84a51e189323e728efc8ed088623aa8a1d0491342450c82751dd93e2280a8a1d1431405476e3708ffaa3b32d345a791d7857e0af4691512f85ee0cbc08a912ea3ab22e404688baa3a72b4c3d48ad0a3a3381c35351cf8e8a043473151cd8ea60f7c8ae51cb9522176454950c5a18a1e8c71d51c99c0e3b7c35651c795a62b4411c822f0eb9471617a8d26a3871d140828e629e2f09dc78b5193806e464a8e0c7e5211543e687c87489fb715e47ed51bf86863bf28dec6d30db234a28ddc9691afa259a8dccaa504322a8a842c6290c4642143a851b7a3223d3c84651b58af2416c70291b38f9a138a8d8d049161a353480e8a9b15ba46be5558ac0a35b10746ba51ab9e9e467a8d4d1710a06469e2358edaa34b137c3ef84d89bd737ac80951a398f6349a8d0cedb0f2e03528cfcf090efe421a8cecd291d961b4c393519b89c6136436c8e04a333138c3f084dca32f0a143a85195877e383c3a89193850a02a28c8c2a1055a348a8c7c4a9093234a28c6d0650161462e569823715a1462683280aea30f34fc69151859172107445d4c2d985a3d3a8c1d0651ce9460608a8d26a2f311148bc4ed39da631a4693515d8ea618748ae517f83023d428becd7d1a8a44428bdc4ab0e8145e6798843d1a7a34928bbc0371c7202a28bacb4d0d262d3a8b9c4a1226e3f4263bcc77210145c66b681670a0545be0478d22a2d745ac848516d8e8635dc03a908f07b61d028b5c4f9219545a66be8f26a2cf3cc47774fa588423e94691516580de3b6a8b1cad3046a2b428b0c401082634928afc75322ae42143d18f0a992f33a464b515d8ba241ba842c753210a3c840ff9156a2b7348c83281811df945660c1817d1cad455e04480871f9e41928aacd7922a72e448058b8ea2a31d0c6928fdd08023c62801c06d200642228a7c0af0ef202c264ecc9d21814536222843d1a49386e2028e1aa29713843e184daa293350480551478e8200c4101804b1c5145160a48f90a287372c4f8514195220814549513f9332053c4cb513d8a4e189c38f513b8406012c83d51398e8a14b424c90b2a26f01d43a0513599d234927bcc4b91ef144ce25c84bd1d7d3c9e6c48f270e9144c63a18f4f210d387670e84090e8544be1008e5aa25b07fc8414ddd9bba1d42895ce071c1144a63a183db080e423a893ce070d51449666f8d98a2473cdc781512197ea30ec691511f8142398a88ecb91171e0c8c190875ca23718846ad4e198812) (ReplayFast.packedGroup 6 0x1d2c84a906f0a46176c8ed8ee909b2138439283b91fe632cc79d531b8e0649e43ad854f0a9a15042a3931b047a4c64880874b01ca425c84a851d22e249cc79b8503191e0f8c1ef87430e820a8c98082af1d5e3c2487b8d1f25864b1c691874917f613a490e9099237a403407284d9196e10a47364cb7a6124c2a90ec7030dc213642708beb1902188435087251a1a340c852921d196e11fc93552c38eb230d437091e706761d1c80092c31bc943de38191710a3a1d6487b931d186a1b846fd87510f4e3db619d9000a63b3c243a192c71a4602dc72b50f79e12147498593090dc233f491b8c35258e4892880d31b24f21d6c2a685410a8e123c2438fa70a361d0c6b683df0a124c3497f82a3055e3c243a0930b26121b8467e9237186a38849638748a637153498d4f638e061d642a7854d0a82151c93c93191ec64c6e98d9101090e1d0c97f9164a2031d2c07290970a46440298dcd6d22e2140c290931a9ec74c7c24784870e864bfc0378f6323263b6c3a08751232a43da98cc75b2632041498f848f090e4c743a18d6d25fe01bc15182af1eda48d40d5531f8e960394637531d8eb61d6424784870e864bfc03782a3055e3c240d58c011a46403e807827720014c663ac875b26324c7424784870e864bfc03782a326020abc784919326161d440179262a63b1d2c0729097212a148c93985030c42323c1f183df0e861d041519301055e043475781ab1e1230040e18d23248a1d2461a87510dc204fc6fe8725186e41ec350847f0ba6320c8528cb724d54c668b8931926371d2c0729096a63335b47d34f6d806e3db43a85317a62e1d1a7b9cc6b181e349a7b6ce0f005e3db47b9531788423eaa79dc7531e761c5c3848f6107a61d7a964c74720ca4b248a78bf91df944b613e807b055644b298ac7491c423f7486887eb2195487e1ed921ea3cb0e848f2531388c63b6a988c36124493b963ad83ab1dc943b6876871ea61f0c5c3a9530d80de3abc3a192110e814c2e0588c37259538e67998e38a61300bc6a9ce0f09b148162919204a10b188484251a9a60246a27e1cfc31aa535966b28990a4ff35944c74d5f9abe49fa8d6c8b9117647548d68746a60f1a14344875ea60b063c0be908aa60712cc3a0811b095e1d12980c2b50eb54bfe06d8743091203943a551b7a36e1d0a97ec3a90eb5487e90f87429d33041474c52fb9fbe1d12976d2ed0e8545ee037917a9d473a8c3a55269a4d21d0a924c6fb249147a61e291e8a2db01bc8b64fd59faa1d128cac3bd232947ee8fd8758a427484c3ac52df80f64b7a8b8c52322e1467e8cf8742a5f30d941c052f79f463e4297ac74903be0d847c84cd58e4a1ff438f51b18a66422a879cc0518d6349a87dc6fd21f53f9e3108fe70dfa1bd476591bd21e54b6e5608ac325b62af2671c759067a3c5477f52818eb20a0c7f54dc59b5236ec6e292810e8e28548ea8e7f1ac240b46dc8d4f1b82338c54e89a1155e372c56289f115c2280c81e904f236240a283bd07719aa41d26f3cde70e8d4b760f292dc9d571d0420883bf1d552fbe5f7875ca5e70cf478a52f185f60a0486152efa5de1d2a713c6831c4d4bbe29285811bbd4bb620883dd211d3ed68f88fb50ea54bae24386770d454ba63a18483211d4b9e3a5848f0e96167486752e59e6e0e62971c2810ea14b864f3907313d146ae8d58742986f02a461b80b0a5bf09fc1989082a21344243a34e0ba16e382c85c517b8e8a35dc036917b21114b7619e839aa5b72aec8f9904ca15342a43f69078a45b300491652d99ada01342814d73816e35ca96bcdd720522c3496ad01d1baa474c56b4da39b460c6a969c5030f3e1432968ccab1a514b3e69b8d229ecb3d943a1527b8eb249ec86152cd8eb20a0c86152cb97f6348a671c987131225fc88a8daca16f42dc67190b8990741d464190a298df05e484b4c7398e631bc1cd52c9a0ca38e405552c78e863b6c78482af1e9d4b1670780aaa58746946fd827723d130d68618c3521313df61988279054a082c7be52c191da23ac8ef8f310e9148ce8249047147a412c95292329aab35545ae8fc317254afe3a08da7002a405295ec8b9010a22ea95dcedf0d554ae66e29280a56f170c0729094a56b083c3a052b3824e349a952c99909e2265a814cb0f2052372495252aba5562a92958c743090644a2957c40b1a494ab626d87db09b94aae2f78aa2a5531d140869230a3df3d240bf8d86a2c31d0c8b091eea2831d14255841125421f9484451f1a3e245043a052a780d6348a952cb5f20454a8e243909e9ffb00bc7fe52a18e8a12ac208908aa53f197477b511993ce27a488c85370e914a764cc8997253713c40ab8748a53314cc85952978682426294ac3171c854a4e5af8d5316ba3f0a948caa50bd62a8a947c7470a5642e2656ccad195e1422876c31721d94a366bb84a50a96398a942c59d25094a2e3a3859d0e914a266bb84091bd14a1e8e78740a50b41743a352838e92371e2ce833d0e8d3e1e1878f8698f7152c6cb51259c4a4242648cc91224a1a92606cc0d18f534ce73d874322c2454433a908e9e1f00c47874d4b8eb60d741cd8c752125472e3ad835d061a3a12697c37b0eb549763a281132461496e92d925d1a5d40ae92e902aa4b349648e58d4a9cfb472c92c8e7c9b8749648e58dc29b7f36fc6994fc59b7e)))) (q (q (ReplayFast.packedGroup 6 0x127c70b51dda6ae1d1488c89f91342373c4f98a071cfe40b46a78a9d24b62a6c6a690491c62413c6e691dc9edf3dbc9218740a27744ec3a05175978a45d47de8fc71aa93e363a8820305e63e346ee8e3b049a00b43ae4d0d9c0a343468a87249fd31d1424c8fe89d571d042538eaaa6d31d242958fdd1cad4d9e06e82a91c394d966d3801720294d8e5a68e27169d4d862268748a6bf26bc89f89a0a3e72ad45648acb157647cc557535d86760e6294ad2950eb54d6e18b923e9bf71b7428e849f1bf54ad62ec92b4a6b312c42814ca78a06329c2835357961218a458351ef85f21d1c8f791c4a6ab127c6f2905aa6a70bec9a35351a12a1674647534fa66e06aa6b3c52305f6359a9a6c30d1a4d4d2e381924ca69314942be85cca68f188c3a85345a01a1b8484c4e1b8e8635dc70d4f218e8e41948844c7798ee3c82768c5070a06341471053258e86423c9928ed0a687148c2909096a25b0cdc89653418e8a01d48e7533f955640745638adaa67b0d84849533b8dc2430a99cc74300da3b6a8f1d1e30e953a3632e8e8ca24302a489080aaa2871d2451d92a52285364e3a186771b252fbe3a98f211e1609345f7533786561d62961c7491c424b0c912533586c60d8472b53338ce23952998cd6d07b6439e873922aa65f004c693531186c64c427cbc1e11f2d4cb671386aaa6570a7c7a14d179a36345c85e4ec58e8e394c3d08ec4a6532fec77753279a3e4342992c6791fb94c8e3a38d871e92444427053219b221dbc85f4de58a063454285521d853e1d4a961ccef21a143de3818f42a597311c61c92ca991f1734867852303f93cee6338d269ffb0a0c7fe4cb3805e02a26f1c0d91bc5365e981849f1b2d3fce208802f0e814ace09592b2a15342a43a85263805e00dc9314d9387c6423a931d2630ea144063ac82fb1ded43b638190ec98df31bc3a54c21984a3084707930aa6031bfc2844ec79d8e1d6a728ce5126021d0a8c8c18503554c3606c90969ecb0ea475a4c019c4a423a79acd6d1e69467e1f18e94a51706140bf928aa46f33948494ff780961d4a79ace510192423a7b4cdf70552423a98fc7030e022fd43a952d9957a47cc55d51658dba1d4293cc71f1a0e1c8a7b1cf630eb20e7c3ad531b9e92394a7b1cf630e864c6c3a99279235645947b1874325fe425c291931b0ea6153496c92ff26361d4c7b191650e9649e498f8c351ed21d0c98c85410eb634c491f87ab1cae3b6c8468f35017a3fda98fcf6322ca4bfc3ac90970a464c7c98d87530a9a15042a39279246e04e409f874325fe1d6484b852323564b64037919f035630047b2930d1db6400413b91909ecb467c3a180a9186e09fc8c88d231db6312c7a292d8a46f1d0c26c923700de467c8ca8741196e3d9291bc743077a1d0403e92690eb5459693c931b0ea63d8c2a685210e8645948d592d8a63f1d6493c91daa3571c0c91f51658e864bfc3ad923f0f5645927b4c7431ed24644156806923553d8e97f8f63090e3a8a7b1d2ff1ec6148c2439096a49349243ad4f639ec6121c3a54f638e924c6c3a987590a9a150493c93191ec633fc65490bd1cae345422884871d6607843a3931f1ae3476c82d531f8e061d6498f875b2126390c7498e4d070e0d741558d432002426480891c504ee348c0338d7097eb2fd43ad4ca98e0649327b1d31b0ea615342a0854724f234c42438f62a4930c5c5fac2a71c8534c63ad8ee30f5649327b1d2ff0eb21d6c98c8e5708a2140c18b931f1c860a7c15584831ec6476c13b828509b2348c3a883bf1c1e019c6985319a5fe16dc87fcf37212932de6219309196e309c05452758bba1d0298dc7590eb60e7c3ad854f0a9a15042a392792636390c93a90ff090e1d0c1588701263143fe72192ff212e4c7c29187010a064c641f1923f0e8549d693c85470a8215342a7931b249a424c721927518821d643ad92ff1ec609fc13b82851a461d44033861d0cba43fc84b90950a463cdc8d98bf50a4649241f1850b0a0632a468a8cff246d49262918743263a35b48b88ca919fe492491bd237231943fe93c85470a8215342a787592636390c8498c4124ea3d8c14287510cba09fc13b8d2300ce4bfc243874321fe440428e8cff24921f448d9918d1a1232a287fc7510c3a348c03392ff0a3a2fd636e84d92436383c698c741246a34c27b1d2ff218640047b186e1232d49d697f848f212a49d45fa83872001354e39e8beaa4eb1d6c241874305621c0498c4bf5a5fe123c84b85230eb22fd484c86e10f4e37ec3a84bf5891e4bfc1c390949953142c6548e3c9ec7383c9628f6317ea02a2953c081254d4c3680686e125fe425479b90970a4610ac2198fab09b206b498f8139261a06aa8cbc4d90a46149484b4f639c1e4b140548c3b1fe14c6e381875b0a9a15042a3927926360c5c7b18621232e1d2c07287030eb618848cb875924ea3b3c0b28d5309061d0c76d82af054643fa6a9cecf02c206ac0b28523212a1d2c189831723b613648ca8e0f1c5202a40588d9123ce077c13f828517fe30546cd8d9f21be06728cbc7590fb2149482f91970e3d43fe18783130eb23b3c291816502c206ac87f923523b6354a87fc759090643fc78487511802348c61a86e105e613646938c151b2549d63ad87591d5e1d040378621062e1c0c3a184870cee11f493a848507ba) (q (ReplayFast.packedGroup 6 0x43ac8688d6d1ae63c22934d00d0eb249449a29078a1f71f54867873f0e963fac0ef87491e6e078488d8423251e39b4687842f0e8e12d487d92690a3a127c28484ef233549a63ea90cf0e7e1d2c7f581df0e923cdc0f0911b08464a3c7368d0f0e8e12d487d84b9097a1d6c6bb8409081a1d0497f9269091a11fc34e842f0a561d641d48621081e0ffc0228e1d1e120a8c157931d089a384486884fb1ec14c763a080451e1212d43ad87490a56349469e8d73263a434468f91bd1c0a12a48cb511ba19e1cfc3a58feb03c21d1c0ef87490a563cdc3ad8759075218843ea8409081e0ffc6bb911b22023d9c7288ccd1a7a106c85b8e6d1a1e338498883291bc212b471090d11ae603648435311a01a1d6c3ac934524a238dc85187510b9e4c427b3cf6719d21aaa88dd0cf0e7e1d2c7f581e10e8e077c3a4875b0eb20ea43ea911b0e0237ec28e849f267e1d4428484ef23361094736900d24a1446e867873f0e963fac3ad911b1ca2036470e511b83c21d1c0ef87490eb20ea431087d5081e0ffc7b38ce90d56196c21387511cda403499f925099d307843a38ce922353d9e6928f670cae1aaa880c7d50cb6197c2138751220240347364f6783c21d1c6928f67241d433e8678d6d1c321c0477950cf8c423fac3ea8409081e0ffc6bb8f37219e077c0f087490e8e14ac89a92ff0862108c76d8f091f5639443568cdd1a4a113488dcce71d3544d60ef874903c21d1c2958f370c421f5420783ff226a333432b841b223544d60f0874726da1a9c66991351d35433e3a5848f219d446e88d8faa9fd73fac3ac4ef38a3a3bca7f5cfeb180e0374862874a980f3fac6038d6d1c321c043ad83a71f513ed67da91dca23344648a152db9f6a4b6a7decfbd25714d5e88c8fbd1f6a4d5c6e25233a23248ca92cd1191f7a3ed492c4e7d9f7a39f26e1cfbd1b8536e67de8db8a09b3ed48265051a6ae41426a4cfb51a9139ae88c8fbd1cd53f067de8fc0a03744647de901a9a8f3ed46a34e779f7a446473b4fcba2323f2a7e2cfc52232414a80fd1191f8a407a91cd11913e141fe7da8a9aa2634d5c5854d659aca26a26afcd5f12ed3e566b289aa992344644f94d5ba23227d27a3cfb5153943de7da8a9ea6c34d5c586525ba6ae2c3a895cd5f12e9327e30f86dd0e49301e7f58d7708121d6c1548edb01ba1d2c39f8c069bc33b2419590b2980f3fac3ea8c071c321c046f0875b074e18846b693431a0d301e7f587d5081235dc3ad82a91db6378606e874b0a4237827f5cfeb0eb14dbe55285f315453fae7f5936f1c321c046b68c070eb61efc7aa849f0a0537765628aab15c237729b7d0c50e954b9e07e81111a4d4cfe764832b24853fae6bb84091fd63b6c3ea80d925fe3ad27f5cfeb0e7e1d2c1d180d921293fae6038e510c421d6c1b0874906e21efc3ea8feb0e8e4cfc97392ff1eaa1a8c32f936e9fd7301c728875b06e218843df8feb067a4bfc800865f0d4549469289000a67f0ffc2078e510c42301c2048d77267e0e8c84a848f193e44ac3ad533f87fe103c7288621081235dc3a5848f267e327c3ad912ba256197c1b88f6c9fd73fac39f925b21293fae6038feb1ca218848f38c9f0eb6197c1b8905c9fd73944310874b0e7e4cfc64f875b0cbe0dc47f5510f91da443c9b04e5b864e0bdc1038313022e396a704c6f50dfa1c6c38c905a9b433b246d0512ba58e3b6c3a48e51055e0a8c2ce852b26da4c729b5c3a70eb5341e3918d070e3d301e6038d770e7e4dac728875b225638241d580dd26ce43dc8d381fd0a462fac7a68d079a0e3d1a704c48f0faa3ad2895c3ff26d6333432b8d3d0eb63944603873f091e188420687410faa10242078d77225638246ad8c911c4e3e541d090f71e8638dc6308399072e31d4764933718da1d646938ee106521d1c898907f1eaa48e46318c50a0ff1d1c0228e1f20fe3eac7a79282a26344c49a887489f2b123c3ea8eb4a6d7301c39f8621081a1d042048d7726d61d6c7ca83ab01ba0aa49b381fd24d243dc76d85231ada3bb47b08507194e12b46908beb24963d327cacc0726d61d6c39f848f0c421f5420783ff07421a9c6698c9f23a24db47138d250cbe0e641cb8d3f19d21d6419c833b067a1d1c7ca8f552472468c9b7d0c30dc22faa8d1c32706523d3c6918eef21aa064c8d1536d8d4e334c6738d24a6d71f54603848f1d69431624787d51d694cfe3ac839f0eb5301e92d8c06a353148c8d4525b8e960e8c3ac4c078e96036484a4da38cb6197c7e9875098634cdc70b4c1398ae313c291900b0e49318671b8c611e85314662887411826304460a90d5018a30c2609cc510e823bbc7c880c5182630c685f8d910ede08ec61883191b46367a631d30318c6385c6938c0718123e42895c73d2255474639e91d09fe3019c7f85029a6ae2ad45588acb15be40f469a902924b62c3496c933e98e331c48624f258dfe3c9271dcaab1bbb2b0496bd35725ad3dbe243873f0b994b5e56e92d6a4ff1d2405a8eeea5c339343e885089adf35bc3a350c5a18a1d426dfce210bda49aa7e2cd651f8a36fc95287489b7f35947e28dbf227e26ba6b2cd5f1aca25d4970874724fe47c688a897ea5c3357c6b28f7b12e9446688c92e10e893ed67da875123e23dbc3a94fc593523f126aac6871b31357e6af8fbd92624bfc49752438e8a) (ReplayFast.packedGroup 6 0x1d14037908ca7074e0c693508d8eb242349ce87a70ea24e6c381905ea7371d649bf87450eb60cac9cd8e42a73b42343a2875b0eb20cac7318c5f1c964e6c370937f2002319c693939d27070c349c1539d8e8a0cac9bf8e42a7371d6c84686e105622fac3a9530da6fe4c343a5508da6fe1d143ad8759065642348615399878a1b748d2508da6fe1d143ad8759065646ac28e828520be1d4297cc30d25f146ae8d587010ea54e46625939121193e3e76d8f0905460abc7c7500fa01e1d629cbce511c854e4e7af82af27254e568eb8d2306be0e729c9c3e31ada3d7c78482a31f1d4e466b685029f773eec3a251e5a3ca1d2a8b7d2290ea54af645c88bb257a45ba61ccc3918764b929c7c7031c8531b61cc8c6d072d4e3672882b11ec146e655e8ab5159240fc55891d9237131266249080a43f487c9c5d3430a054e262818de3243d498e72882a3055e498c91a53878e06140a72fc2a31cbd31d67a18c7507354b6e1ae835f1e4135266a492daa2b70e441c9915a9b7f36fc2f18e20a37346e46e851d3a4a242646fe87509a6b49443a850f7996e41a43a85239a09a3efa648c6e12185441e8de9106a2fb13648be9198a6fb1d2c97f937d1bc5374e6ea905116be40ac810d0452042374a86ec751201a49427c9cf9321b9356e8eb8d371c4d30b67848c2d1db5374669191d9205144c613f8331200148a69148740a0473b243709098986730cc0575051a0a2408a6e9cdd3226135966b28dd09f2b3e546e850279aca409a9b0cf95204d357e6af898ca25744ac4c6525b9abe262a6e0d12b131536e66dc8dc09baf375c92d4dd59baa4d826e8cdd11ab5409e8138d5a9b9f373c6485025a04a324285bc7431ae6421a76bced70e91313e62790b6991f323c84a4f479e8e1d227efcfdf0e8943ae8758758a5334a643a24ec79d8e1d1270dc4031c354cf61d0933c9bbb47943a55255a4aa1d6295bd1a3256d30868d1905ea3bb47743ad5251a4a21d625fbcbf718414cee764933a9a633b24698517fa2fe1d127dcce511f7132a67648ca8a3731d4455e91b91bb94e065018987270145f636c917ca3e72b248f98abc9b9b373491c503da07a496a6a8cd5121ed38ee5558ab315962b1496bcac125ad3f7e2bd8fdea3634e148d8510d956a2b2481f91531af22ac485b8ac51a4e2b848868e3aa02f2d345a786950d1e1d7a63fcdc51c613dc67b88c7f202d404e2848dab20254dee9bd90f6a37f022c8df503fa07e34d48e98adea0531d4c57490289f231a3430c86a4a30b461469288b9084222ea809d0131f214e1631186d70e3d4e0e5f58752a33b14246d284ef23394e064d08e10a3633b2c78f4df59bea46c27dec6231f794dfe3ac839f0eb54df63f490cca34f39448d3537ba05e35429bcd3031ff14dde19a8e62a6eb3f9c3a953738dba0efc8d24f479bde349c1b58f90987f2b9c61f8f46a45300c49145371987a311c843523da47a1d1a68fc65b1eb136b61b48d22a0ff39443514fbd8da21c826ddcdbb1f79353685187c520f140a68b190289e8f2b448144d4f8ea228ec895898b1f2a1d2495289a51ba2356c5058e81205e354487b8db31b763ef44b889871342373c6488a071cfe40b46a78f4723e63f146d88d47157636bc88c8d4d20fe2ac46668ac520822b848258d351f9638c46d68db91ac223b4475844b088e347a71ac7bf1c694c7698e8daca3471d6c3ac83a90e7e1d2a659cf09054632ca7d2c8b91176023c7d251f586ce47d2925cd7726061f2489d5177a29e020c8bb4f0d82a6349a9a8c75926a23c347a74ca79c0e482a9a8c27704fe3d3a659ccb3005e09fc9854d559aaa1a927d2c8b91176461495e8fa4a507476469b936298a3300c6914c638e06390a6decfbd1b7636f44839053a3be358280ed01d26c137166dc8dac9fd714747f552b9806a35ea727c20b1c9d4bde97b87489f5342cc26c84e3195646f2867c4091aee10343a0875b219e1d4c1588fa9008e036476d535d86c24d728a1d353223530a684c8c291ded477671a87bb1e853ea63a5848f218b1d2c39f92eea16f2ba43a98c572316454c85b5035a06a4402603c20d20f544d63a48e1920114b8671092e09c330634691528f8a464a3c93952939b923f1c9494c11a1aa30447775311a51e14226e5d2391b9637344d7913f1c6142de8148d789b4f35b485f50158e8240546d3800d00221d72666cd49158e4b6c96bcae125ad4d969b28740a5af34d496b528f8fa2142a822d0452261343e7d58d0f251d3d9e81691019a9e3d1a68fc75115763ecc5628e3a9c23372c91c52c3a05a41246a78d4d1e8e4b0a98ecd611b714a6624c92989c3b311c62592e4a1d70cf477b5269a0924d166a6907ea58741fc814510fa21e23aa670ce311f9543ee7028e0aa6434c843a0511b8dc21c7a9b3c5090b0e42ca7f5cfaf093e1b643698daaa5ab352456392db15b64b5456b9361208a37248988b5f1f8e2d747e1cb991f85433e2048d77219e3fac06e875b05524d9c76d8d6d0e023bca7f5cfeb0e961cfc3a58f390faa14846ca50cf9fd61f54204840f07fe35dc31090cf0e7e1d643ad874b07523cdc0ef81e10e921d1c295911b25fe10c421784231cda4a3c8068d0f21f6425c291817919c2349496184ad1bc249449a287510b9e41d2670c7490eb234f46709269065237842568df51c42))) (q (ReplayFast.packedGroup 6 0x51a9a8c74723464d447cc53b387c641ba9a8c13726a21cfc3a553518eb2468c3a3833d20020784732873f0136425293fc7370e6a395a7c5d1a30ffa47f2911c35f1d0b0a7c742537d8e863494338926e9f333e643ac4e3da0e63d4a98ecda91b76496c4d2902512e2261c4d08e11141239fc81d8a13140a3f2c8ea931ca413348c9539208a20b44146f892e1a5c233d471e52098312482271ac75b1c6a390a975c62125d54abe1fe92ae9c0338043ad529b8eb6339471b523ba4764a6a892d1250e8547d68fa8748a24b3f748925009a2f223aa65ac6e11eee32d438f53a1a5c63fe27bacf7523954c7e3ba8de8a6d71484281936b263d4a063ad92810afa1d1a940c3a725023e9e195875a98f74c0c6bb8c7a9b2f1d0403a8d969ee74c5c0575167a2ce1d226f1c3ad01c607f2801c15d135d37ae3a0802f00263a1a94dd29b1bd548ee278923aa3e72ad48f95107893212a4883523f8a4a15f48cd52418eb20bec920522d8ea2188c6a64d958e7e4dfc6ca8521245a1d641a68ec90dc248fc381930d228616048018faf1bc64ed46ef4d95a61a365491f922d0dc21c0c3ad8f730e8e339471b82b10ea61884290871e9ee748b491f8c591ee61d2437087030eb21d6c98685810a4a4bbc6fe8de31dd21c7c24387511f4e18849288d6d0ea60d0c9d04f739e721d643ad859d0b46371c6a58e5f1e2a3a7c7b98efca45b1cfc9bf923f0eb648b43a390091d924cdc1b9836f0a364c346ca859d1e7215dc801870326fa377c24393131db63e9c9118f8aa0134c3491687470aee40243ac875b24fe30d484c90c326a23e4c14287512766365491f875b0c461c0c3ac930d1e72339486a8e37182231e41518dff0672349c76c92ff0b620c4c68392c6a45b40243ac875b21d24d4491f930d0b02365479c922d26e20dbc7778fa3093e37829b8c759067a4262804c73f201149fe98687470b3a3652804d37f0e924c349168d94a18b028c77b4d958b02146c6ca522da47e1d642ce8dc7245a42643ad83731d924c342c090032766421c97f90c4a767121c75a50e98eb209dc874523f8e7e48fa855c535215548fe91f8521261a16046ca523f8a421cfc3ac875b247e3b2479c930d276615dc2ce8ce50b4e4df46ef917b091e121c804849f1bc140263a483290f764c342988ef1201249fc9b8935ca7671d643ad923f06520c9c3dd8f390e8e4ecc8ee82a30562485c3a98e67226a09dc1a18ef70dc22faa733cf390b46371c7338efd181e47f47a653b38eb21d6c19483270f763b249d983610e914ece3a3875b06be41941ae8f390eb24c346e38f212766160471790031bc602c291fc7590eb60e7c91f90930ea61cfc3ad93bb06c21d229ddc7591b8e42643708beaa7734e5435553b78dfe4e12918d1111e4d4ece28d85811b2a3ce424f8e0f1f5e1b8481193b3213202749184ec58e8e349c7a48ec4a76b383c21980a8a62735b498953b38eb236546e38ef6a6eb0c5c9ba52478312491a9d8cf630ab940ae764933721113b160c88ec4a7574cdc858531da63a38c2828cadb1c6240747e5905120962d7c82093ab2055374e6a48dd2a75f26846e289889b073b2499b8d82a1db1b7487653ad9c0e3b7c3524c078e8204446034f0da5363c329d5d0451a922b5a835c28520d54ea65fe80b0a74f485c3ad51b78e8e41946918f03247a42ca918cf0324623bf2801d30d1aee01bc801519182064642911c15f25ed3cfe7338e531e7e1d2270ecc0f1df931fe8278e69142a3f2c7bd8c7ea3c314cc8f04c4f9f364a0c62790189f7b1c3c7de522d9e721d646e385a31dee30a49168e1d24454e869d091b6a74b47ec69353a39b8e41529d0c071055a3b6a7a7c24d1f6146de8db8f4f00c63c229cfd2292737040408b8d26a1371ef484d51cd9db202a2808cd6d02da140a918c19f216546fe8df8746a4bb446c96650f5895643d2683cd6d1a0d35ee0188d7a9a9b35343a850778b02129c1df9076a11b1d4436e804d008a1d4c8468740996f1d047848cb71db546867d187489f033e046914cc98d0619fc0f283989dcf161477350778dba3fe2633d0c318ce400290dc7510ea617441df921b20ee3322690cd21217936062638e0aa11b187c90d52f1a5e21d62971c6dd25c6324285bc459216d37669b987409f373e6c6ec51eda3da4b527d0cc0320f9374e56e8dd29bb337648d18fa0a55b26947ca4c3392e2357a986d30d18661d143ad92ad0e0642349bf806f22e637a483987590e7e14743a5850301b235b46c08f3723421d4c9c98f6d84ee3db28d0c2b11c6e468499a530d98664ab4846873f0e8a01bc98681611cc530ce3a2875b06561d629b8d371259630cc691506d850a41b272fc2a325530d7c71b52ada55a423439f930ca55b4ab4846937f0e7e1d2c84992a924a20e1c06c8d80a5531d6c956908d0e7e1d2c9bf8745212648fc3a987f70a464aa43a886dd1cbe486c3a0807d24ba48c498187010a0603643a287591bd24dfc8f393930e8e4e648074e5f8e964dfc7c980d920020e1c6c052a9a5521d443ad937f255a1d14849835d1cbe1d6417d9245213201a419c90111cc54aa6956937f1c8648fc7288753255a4aa43a0870123994ab63a2875b06561d626e9cfbf1ba541a64cc8997253a3c329cec3c50afe4e7425184971c0a41a4956539da34a3694834508d8a3a) (q (ReplayFast.packedGroup 6 0x140c8d390ff27b613bc27493b11fc2332c3968ccf1a5235c43688d0f278a3ff43559075214632946468dbe9fc34c343a387490a564f7c9e88f9d27624dfc3ad8d950eb237848d58feb1bda487c3a093430a06469c8078d6d21fe4f6c27784e91fc234a46b88d0f021a00bc0d580b11f1e498c2108ee326d13f863a8930d1a0633f49848fe11f260a0c13f8f5b212a188c35590a31cbe33a466d8f809fd74dfc9ef875b261a1d249e887590e8e14ac6f091ab1fd637b490f906b0e813fae3a493df0e8e4f443ad937f0eb24c342958de1235643fc928900d1f5610b49098feaa7bf1d1c3a493d1261a4f7c867937f0eb243fc7a68ec90a564ec48ed8c6f232e10b41e290dd1f554f7e3a3874927a24dfc7a693df1d921d646ca930d0a5637b4807875b21fe4d6c3a9862123b64e3470d8ee51ade33b46b693131e120abc1518d2317ee2fec8cb914f278e1cfc3a88d738a4a417a6b7c7470e924dfc3ad90ff1e9a3b249ad8753261a14ac38186f50dfa32a47218d6f1cae0abc8068d73200249447848f932119386e3ac8ec923b637b43a98621261a39447dc8c99234e386c76d90870e06395c0228d730e8209fc9ee8fd324353b969bf875b1e9a3b249ad87590ea618843a387491b2a43fc9c68cd1201e4f44986852b1dca33b46b68edb1e120aa415782a31ae6348c72b8d3717ee4db48cb873f278d3b963a387491b2a4dfc87f8f4d1d924d6c3a98621261a14ac38186f50dfa32a47728e051ade395c85c900d192e4004690cf930d5533b6668874720de3d846818d1d1c0a382c6758ced1cad347668e8d20a71b33443ad930d0e8e1d24295846708d211649938e571dc632a49c6906f19d6340c87d53df9d921d64986852b27623e749ef8741261a14ac6f6906b0ea2044c0d590ff23b631bc8cb8e0f1ffe09fc72f9234a7bf4c3429593b11bda43fc8ed93dd18df31bc39f93489bdb35dc0378f9c9e9b4f4498687470e9214ac85987470e924f449bf8f4d0eb61d64986852b266e37b49ef900f0aba43fc8ae8eb706c6395c22c90b7210e34ec898827f1c7e40347b9515d8e921d6c87f930d266e1d4c310852b1ca20abc1518d2322ba48fc208846708b21d0472b811320d64d2c0d5875120de300c2e990bea47f1d6c98693370e9214ac7848f8f016e2fdc0d593271cae0414926923f02c243da8aecd6d008a1d048ae81ab020a476c9ee515d97fe453c3a891ab22b94f7e98693d10e8e1d2429593d49e9b4c342958f4d21654f768ca9196a7b746ac9a18508a7b314848d58508a6b74d6c3ad4f4d8eb60ac47a64c7f98fe1d629d8d3b11f394f5e291905ea7ab15ec9e9d0cf0ab93f7e8678fdea1ef1d2c06c909698ff31fc87b53d1893e4c32685c7470e9214ac68b8d0aa79f1d6c99b87590562472c1058d23238a30d28ddc9671c6625a267accf519f646ea9e6ccf119ee46ea9e5cab119394f26707803120e943fe2ce90fea6434c8460a81aaa78f05e476753c598fe466e31187509937100c64d4dd58a423752898d1310eb1443e65f910e9b3b1d143a485371b39498e1589262a5b74b6c3a351d38a46474a9c8cc412721326e6608c9aa20f441c8cd5209a4121d1285bcd77216d4e8e79c93a2985b30b43a14f8f9f1e1d0a7bad1a31ee94d769ae87409f7b1cf47de51e1a3c21d127a0cf410eb1397e72f875aa5f30a7c97c4ded9bda4c329dad2ff27694c4e97f9312a0231c0c8084dbd9d92493299ed33d0eb536566ca874a9b6736cc6de510f9986443a9e1c759050a3fea685c4a9231e342c6f34c339ef630ca9e0c0e3200941463a58d07090e3ad291cc75115764a4491c518ba61a1d0c9a091c30e8235dc1ed908ea53b35e494e918b20a1399e291875920d6417c3a8510fa21e399c3a151758a3a127c82d50cf8812433c3a14ddb9af240646ed91751f354ebe73f903b142a280c7bd93af1c2131fe036906aa70336e49c08c7ea77f1cec390529389be1f2c27050fda1fa1d62810c74b03c242726eacd071c893efe7df8dd520424a4a993d3271cad33863a38a1523aa412c6e18ce0a6532ffc9944e358eb638d40d582ab18a14c6e832931aa77b39441589200a777410480d91df147930063a183e31801402680488ec9c5f39447214f4d8eb64cdc94a5269a4d24b5a89ad33713f1399e476914d11d53a8e3a580e3074a3a8a90bd2d71af1341e68385810e894d76105807720f5414e6d98dbb12e2261c4d08fc9227e37148298748a5af2acc5558ac925ad420e1058077210532765638ac525b22aaa987ce510cee4c3c7a152e5857a4b92703c7450e86482c33f8e070d0e395464e908a9fdf1d0c33b861d07c63fba937ccd324dd3e8e33a93709d8b1a2c1cc4f2d81063cb27ccc7470eb20e7c19e835f06ba43947cc90011e2a0be417a827f1d8a348a94bc759238a4a5c6934d079a0e1d641cf875aa6e319647ac4c3f853e30fa683c57d1a0d37fe14f83809a0f1d1c39f87591f4e341c3a1833d1bfd341e8558d949bff121c2908e8ca15716fc2dd85bd0b0215f43a387450eb23e9c3ad83a9067a3a32872c75904ee4392746c759213240049288e8d0ea1326672883631c6d4aa63ad83a125514d36188934c99371d2464d8c9921553a361418e8d069a0d3c7ac8dfd1ca2318a63cc2fb0ea21c0430f911aa1573f7485552db83c24b6a608c02f020e) (ReplayFast.packedGroup 6 0x3f143a28b5b14760ce46298c4d1a86105c20892831c4e4afc3558dc30cee4ccc22b89890ea62ba494890cb134e34547ca918f1416378482185791a8e1d1c50a8e7525b62fb474092b3025a25fc81791c71aa24a947da532d850a1d4436e87450506466c19c83a318aa31341cc8c7323fa3e4c3ad91ab1fae4bfc06c809b0e4a1d0c73a87030af23d0c9d58e510806105c99652eb8e7e4baa6bec3a31fae1d6c6be833907460d841cd8c65189a31548fe8d4324ad4f767c98de2a4af0e8c84c8ef71d920cac8cd82850e8a1d4436e857922723c9439252279ca23d126bec75b07460ce41b0839b2356314c626910318ca026c77b53bb892e36926aecd5d1b8a38c47e5904b2775440e74591031df946ae8d581fca2d31d2c0bc909ca7573b249d5506b8eb20cf478a9054a32b0f147d7517ba76243026f1cde31d8f466c3514de3875a378c07191ab9cbe42527b4ce511ed1465e6bb90cf232e02a2963c61b258e1c828d0c53723413f9613b833b06b5487e9538d23248e349a96fc20b05564b7a995c5671e2a48c41b2932aa46348c43a352d189b2138c68492d09cbf397c90f81ed03de42ac291875b1fca1bfc37b91ab1d921d647d38de11d8e1d148bd8fa91aee46547078741015241ac1a48751236647e48b451ab8eb21d6c0f88fe50e06424c29191ab0e021d4c9c7829f05561bdc37f8e5f243e07b485587431ede33943a390ab23b641946be92c51d153f9672f921f03e207bc855852322e21cfc7f292270eb2495c7b785cd0e86123c03791db27ba32da92bc1f10e7e3f948e98759244e487c8b8875b1cbe07bc85585b71b8e1d2492b874300de476c8cb8edb1ff230dc21a8eeaa4af07c439f8fe523a61d643ad921f24ae4b166e383610e91495e75390930ea605a48cf50778c361cac963ccbb0d4d480e9018502986f30dc96352279fca07c43ac91db03e21cfc7f291d30eb21d1490f91710eb6397c0f790ab0a463fe42708c81244e1d0483b92570ea2465c14293c3258a2fac61d87531d4e32b43a18c4b1e5d32b63ad8487277a32b2913c5231cbe42ac90f84e103e21cfc7f291d30eb21d140f681ef244e123c8678c8f1f3a158419e8746a44f148c72f90ab243e13840f8873f1fca474c3ac875b244e3e749bf806d00ee01943a184871ede364c2b08dc70ea61d1c3a48ea721ca36b29bfc7590e7e07bc291906b26fe1d42913c7590e7e07bc2918d7720d64dfc3a84fe58e7e487c8b88e5f03e207bc8558ec91fca42248bd8d770eb2489c9ee8e670e81489e3ac8ec90dc21b749138751229e41ac3a08e970e863b6c61693a727a13f967d38758995b1d6c2918e431c6e05a42818cad0e7e3dbc65a8fe51d71312e62591cc9c2b3d7470a9120a2f71d148679088a5e339442328f450a05397e72f873f0eb6487c0f881ed03de42ac978917b191e33941af835d0e8e3e643a191891aee3b6481590e49f3307c40f6873f03de42ac8bd8c8f19ca1d1c1ae8759243e3e647d38de11d8e0c9c3a290051e920d247934f9983e207b439f81ef215645ec6478ce51f3146263ac8179243e07c40f681ef2156148c8c4921323561d4438f91a924ba401c3515189a61a1d1c7d38ec706520c9c867918906923c828bdc3630eb21cfc0bc921f03e207b40f790ab0a4616dc243848f22f61d0c3a8930d276e359c9ec83711bc20ca419390872626312c985850b026604fc91d92271b1e3daa9ecc743261a148c8d593d9201e45c43919279258e346c87c4d67890e1d0c3ac873f02f2487c0f881ef2156148c6bb902b2356359c9c88c351db14bc63ac873f0eb605e490f81f103de42ac29192f11ede17343a1848f261a4e246bb806d20561d0475390f50ea54e263a190ab27121d047768cb326714e2698690f527121d4c1588f44a5e31d6472f873f0eb605e490f81f103de42ac29185b725e21d4474a8fa7192a1d1274ac7590eb63a9c71b87531ca23a5463c8df721863e4c7ad4c958b6e1d6490f81f103da07bc8558ec91f4e3b1c1948c951aee433c6aa8f931dbe02a469f813f1f2602bc3ac9227253e371c762d3291a453556855921f1f4e3b1c8678d771d92325439f81f103da07bc6aa8141015135561a482831be635547628d98a5e31d649788fa71d8e464c3a252f18eb20bec86192f11c6e3e4c83f4e5f8eb6487c0f881ef2156148c31086230ea61d443ac8e5f22f645dc753902b232735dc8679192a2f71d6439f8f6f0b9a1d0c247919324823b248bd5177a15633941af874722ee40ac90951779aee433c8bb4e5f8eb21d147d392129d4f3a9c3ad521fa43e1d6263ac75b06ba31d26cdcd23053e4aa290fc49f0e8a3e9c8b9519b850a466a6f6c75b06be0e6c1cb8349187a4aa29a1cc9f0ea14dfe36e86230e3d3446688871ea32f383c0a091969fd707840ef93d1a7a203646ca53dba0ae416a9efd34b21794f4698687470af24c343a387490a564f449ef93db1fbe3fac3a88dfb26fe1d6c3ac8de123564d0c2818d6d1bda487c3a0810d005e06ac6c8907b182a300c6cd819d1cbe437c9e787531ebe4e4c1578c3505f2367a9edd3df26fe1d6c986874927a21d643a3852b1bc246ac9a185031ada4f6c27784e91bda487c3a08f0908ce469c2ae4f099e1231fc76d51a7a6fe1d6c986874927be4f443ac87470a5637848d58feb0ea237b490f87412686))))) (q (q (q (ReplayFast.packedGroup 6 0x38b61018311023238b26c1cfeb219e341c24092ef0a4a17346c191db1e7e0f143a882851b464a143a44da39fd6120497790cf24ce360c24f919f1d521d4a79fcfeb219e360c24f8f371a0e12047d784e51e7e368c21b4f3fa19e341c3c985690e8e048c79f51f587c63faa6f1c7451ea6424c9269073038a42f2933c52124cd42ae7c98ec9201a4002933cfeb24ce42ac7b74ead8e8e419488152678b7216cc9338758a61f0eac07191aaa4cf499c3a283a90b6e4c3c7568ce50e8e378c3a28fa707523cdc63392850e9205f48fa8fd4a4cf1d6493385b71db6378c82e8746a4cf3b6c3a383a924ce1d4c24f8f37261e460437090ab18b60d1c6f08f27224604dc99584e09db70ea424f8f37230242ac672859d0b4e3b6c62d83471bc20e6c8d08d8b18ca3d1a76dcce507524c3c8495267a3021b845f5530fa3021b84292873f1dd146068c087589c5f336435551819fd642ac2928f6f1e6e0ea48c08ef72186371c7d387450e920c9c19c83611bde4bdc24f8de0a3031cfc8c0534981c646aa8c0d18126921d646f1cfeb215614942e68f371f260ea414191ab25d61d4c18b8de31ca238bc9878e1324a60c9c1a4835d06be466c1428f21265b4cb43a84de3a15614942e68f931e6e378a9a4d0ab269217042dc8f6f1fd54d268c093491e6e33941d087591fd63e4c9878de2a303121c7f54fd59faa46049334cb78a5637a268dcfa703553f567ea8744a59b3e9c96653338b9e1bf48504fd59f4e3f52934cfeb198a331c7384e038e7a380a9e3d3c70e9539a66ca89049fd71d0c6cac75b1b2a3fac3ac4c398b4e30e268fc73f1a3d36fe01880ac9a0334046df50fd8eb20a1487e4cd186c2435273bc1db2355369624d8da49a7334e49ba4e7d8dba33526d9c20320f94ace39e91b09a3f123c68f4d399a723e1a7f5c3a91fd64aca778c1df06c23bc292bce1f1a4d3e7e7cf87449fcf1cf47f353018c4a186475f531592d204bc4b3535fa04a4d7c6e7512f862a44bc1008f9d260638b279ec7451e7a1dd47dd4dd59baa1d2a866d0cd21561732997c74b03be0e8484e4d8d875638aa90bcdcf254a2682955cb9919f24aac88b9216a22345043a04e3ba68a38ea79dd0011e76430a7c8c75905e64f0a6dbc9891ef63712996d32d0eb60ea43a292ff2566026c13b827f0e86028c04f849f1f2636dc7c891111bf249343558ea90e923634644932f0a3a1b748d991a51d1212f41e193071caa1a0433e8f78a2231d6c1d4874525fe4acc3a18403082e026c24f8f9306923784888905506c21d227c8c7430e8a100c20b827704fe1d6c7c98579265e0d241938efd1d16303c693835d222347748888e511d6136de3a2849f0eb60ea46db8579265e3b241a48f03240d4cbe3a3875b1bf2390c8499201053e348c1ae833d21323bf40c88c031a4e317c7434db78eb61d148158f9d1d5236343a4539b8e82012c9cd8db71b2231749975111873247747138e759ca21aaa6c6d0550a563632996c75b07521d147c9932d050609fc13b828525661d443a18e750e7a3acc6f98753062e188c7588e031ca23ee469b84031e86348c1b48749221714d49034e758eb60ea49598743050a1d44141932d1f2639d497f910b0c461d142bc849f1d6219c433a8e71198a1cf4701510b9f264cb414182850ea21d6c1d492b30e8639d497f8df30ea609dc13f809b18a631346a187450e8e442c1a091a11d1644447c8818d1a460da414f91dd0e7a1b748cd8f289be7187433b8eb09f231d1424f8749050a1d441418f930e7a147436e919b1f2237cc7d184df0d0e1a441e183bb262a49ac9804e758eb60ea48d54ded8a0633fc726509f8a46148484f4d8fa52a1d4a9bac73d26e94cb63ad8339265a2f0c7cd8bb5203235f451d874918aa31348a983390eb60ea47c988d3050609fc13b919b050a4acc6c791ab16b61d4455d8743120a31946348c6b25fe026c1ca8ded17322a8c4b388b91cea348c6bc8e911a6e4afc92b873f14e627e44bf8dc11b6625c44c389a723be35846e28fc91b9e281c73e8dcd140640ec8169101155e2b147ca8a0d207240bc6a88fc52086351c5f687450af24a9424f92431cee4bec6688e69250649a2996c745093e0ea486785831bf640ac9288750a50f3c946d5530da19e4c343a18d77080e4a1a6c7cd8f0746029c8d54d8f8eb60ce41d18d8f065642626c7c27f1afa1d243ad83a30e8a363c9965183a3061d1a959c0d92355495e3528fa31c4d363e19c8d8f0a564154639874706be4192996cbc31f362ed480c83390746426476489f91f8a1d141428abb0ea20a0c5ad919b04ee09fc4698f931afa28ec3a4875b18aa31348a983390746350c36e932d06c60d7c95e8d2323563f5c6d98d3725fe036406b80e101361d0c48291df1ac236e46af9207082e104494192bf1b8626244d38f951416410c92b8e2725661aac35286772666119422b873f0ea62ba49488ef3219629cc84e916902ee351c5cc872512fe2fb46bc8d1b1f92463c6e78de1140e15e481c8747142a39d4817812d1aa2471c9528fb4a4af1d14626833918a60e548818579267d4ace3a283a3235603643a18ec9240e105c97f8d3718aa31348a98e270d4a1cfc5cc92b31af1481e9038744a5670e8c539874906be4af46d991ab01b224143a191df1ac236e46af80e101ae4bfc69b836313f2) (q (ReplayFast.packedGroup 6 0x9fc7f881130d563cfc9ca81ab1ada300c6c88d83217d47368d191cca6431d0495381ab264230543a88d910dba4c228e6c16926f14f467b1854f1d923a5a9d3cf630a9e3b2474b8748985b142428692491b161d4a74bcea91b261d4a8a7c3a103c246aa8bdc7451ea637a40b187751fc61d028e0d1c121113fae62d87409abb41cc98f4e699cd235747f55301a6023faa978d2f11fd536566ca917a9be737cc7f54db79cd236da600cd9518014e0673493809ccf0f6c7f54dad87b63faa804d0091fd53c8e7918feaa0a341447f553af9cd24eba9e0d3c11fd533867348ce0a29b45347f54e079b2a381a957d2af1fd53e8e7d18fea9937326c7f551259b2a4492937cd9524dd459e8b38feaa63b39a498e50539fd639a4829537d9b2a4df27f7cd951fdd4bae9758fea9b8b39a46e24db99cd236e26ddce691b75353e7348d4e9d573aac7f54f6f9ede3faa9b4d3691fd54cc69988fea9b2736546c94ff39fe63faa992cd9526493cd679a8feaa5d3365497453579cd24d5a976cd9525d9467e8cf8feaa5434a847f552b19b2a4ac2944d2891fd545068a08feaa5834b047f551619b2a4582699cd951a653b5e76b8fea9ab335647f55277a4ee3faa748ce911fd549f693e8feaa11f36548475265a4ca3faa8ffd1ff1fd5477e8ef8feaa2d736548b54c939b2a324a8bcd1791fd548469088feaa403365490052059b2a48128a8cd9522a144a66ca9128a26744cc7f54c8b99163faa92cce6924b1370e7348dc29cd739a47354fc19cd23f0280dce692035416682c8fea9fc73f8c7f54fd99fb23faa7d6cfad1fd53f767ee8feaa6ff35647f54f319e623faa76ecd951db93ace7598fea9d3b3a747f54ebb9b2a3aea75fcebf1fd532266ca8c889d733ae47f54e7b9b2a39ea738ce711fd539be6ca8e6e9cbb39747f54e479c8e3faa730cd951cc1395672a8fea9cb3365472c4c8f87ae3faa797c3d51fd5312e1e88fea995b0f647f550c19b2a4302712ce251fd542be6ca90ae9dd712147f54c378f9e3faa6c5c3e31fd54cae33a8feaa24719c47f54f278cee3faa62dc3db1fd546062328fea9db7105c7f54fd588fa3faa942c7d71fd5368e2418fea9823121c7f553ab88c23faa7c4c45d1fd53d262408feaa18b1f4c7f54c4d88063faa85dc4111fd534762218fea99bb10fc7f5525f88723faa66fc4511fd5360622a8fea99df116c7f550d188a63faa9e3c4571fd54b162278feaa22311047f54d6988763faa78ccd951e3142466ca90909e7f365484753b3a07a3efa8e1d1c30eb538f671e8744a5473fac97f92a2a3873fac8e18e5124ce0ea40bc86770ea60c5c8ee836327660cac3a283271d923cfc8b48f371ad24cbc0f0835d0e921d1c69391110a56052c85e4d6986ba35a28e1d26702f24cbc9d9832b0e8a1d248e181071d92499c1d4817922d23cdc96281e10e8e14ac9e38317222213c485e90d119de36029e3cd950e924ecc1958745258a499c1d49169278e4bfc0f087470a563cdc3a991f51cf636067f5874706561d1420b85791b023782962cd9524ce4f1c97f93b306561d148478ec9075245a427f908b0a5607843a351c3a7660cac3a29267278e4bfc6298740a7673fac6ca926707524f1c97f8d8f2766470c9a08d770e820f6c84753b3a7660c5c1d4926702f2363c8b48f37278e4bfc753924d18a61d04083804b02de07243a484f1217a14ac0f08746a7670ea49d9875105f64f0a9d9d3b324ce0ea43a98d8f278e4bfc32c86551fd636549338179265e1d247ee92c521214ece7f593b324ce0ea40bc8e2b0ea618846c791691e6e4f1c97f86a30d564d44920932f03c20e1c3a890930e0649f43a09341258a337a9d9cd9524ce0ea40bc8e2b0ea618846c78f3f22d23cdc9e392ff21320be474c8eb10d461aac9a89001265e078413f8277013e470c9768741020e4ecc7c3925ea76736543a992ed05f61d449d993950716424c38192c519bf1d2429587531fda3d848378cdf19ba34742e78e0521753a667c990009b1f363c7f54f3f87523cfc17a83392131363e72886771b1d3cfe93381791e7e4cbc3a44c539b2a480279fcfeb06561d1479f874108223b2493383a922d24f1c0bc8c531d3207843a34c539fd60cac6298c4d218a3d247488746a18b3fac19582f5028e3a443a3834121893cfe195874505ea314c62681791e7e1d247c493ab0e8e3d2460853ab8af214ac9d54f899fd60cac3a28f3f0e92041c17a8c53189a350c93383a922d23cdc0bc84171fe6051c7c48f490e8e15e42958e0b1bc23b5c399918e9e7f499c0bc932ea58b0f8c7f551119fd605bc02591109a3f365484753b3a6a60bec3a887411bd600bc00987531d06174c7f587530e024eca9bcd2672139380e7018fea99233fac38083e30a053fb66ca8fed1fd532de8398cb69c8b148484e516f9fd635b41f1916e9b9b37349528e309b0749849e44d73877e383c83d4dd59fd637547f58d731f26341c6c18745090214942e68f391c8a196c3ac87511f4e3f4c64891ab1a0e10d49bc911e9c8b0e8c3ac4d738eb23fac6b98d830e8a3e9c3ad8d070902149472285cd07523ce49299093261e394468f8751258a49426b9cfeb1b061d147d3875b1a0e120438185251c8a17341d48f39261e4bac6b987530ea23a9c96292509b071d6c7f58d83074237526c1cd830eb1) (ReplayFast.packedGroup 6 0x3cb40568e0f22f93a7e1af829f23b9499e68392671822328270ece1d1d3d3e9e8d092f722ce37bc860853d1e1a1422977c52125de0e7c3ad52ef8eb64bbc608873f219a3ce47d391ef1fca4bac728929b1c021d1c3a4833d0b460d6c91e8f9304fe466c69186a506be4b92975d1ef25d61d4c3ad8c110e7e43347d3916d246e42646088fa706720cf43a38ce525164d341c05237a3de4bac3a98fa71fca1d6c608873f246e4332975d2ef1f4e4bac7c990c2a46f3ce47d387ab053e0aac91b8d230e8e0cf491e51ef982247bc728916d1ad547be39f86e117d61d4c60890cd1e723e9c94a929b239638043a38749067a16842cf91ef1a0e45cc9c78ff909c2140c65a8c811d7135ae39f86e117d61d4c3ad8c11219a3ce47d38d6b0e0648dc911874721b60cf48004d6b8e7e1b845f58753182243347d38dfd0ea20bcc17b928b1ad63a9a970cd8b25c14bce25f84c30e8e4bcc73252ef8eb64bbc7d39172a5df4bbc3a08f6f1e724c3c1d392cd05064a047d3852525c64e848a58ee71c1e0efc3a8936b24921d4c75a92ff276a392c03d87030dfa1bd47028f5d1c2a4b2275ad2811d6a377a725c5250b6a188438f5249874e49229b5cc5b26d54bbe7b78f39261e0e9c966828325023e9c03a92ef1cc6392c089851b02324e848cf93b50ea6377c7ba8f3aa5df01d41d392cd05064a047d393a1276a3dbc79c930f1d6a4bba7b7c52125023dba966c73f0a423e9c3ad83a7259a31e49a9875322361c0c5fa528b9f4e392c629874102064a2c68d52dd86c24b72616c3630eb542a63a883bb0bd242a2646cc8d0eb1318e64687589ed31d6c7b48c6318594e1e7648f3f1b1e4e1c7dc4c8d991a3adc67e8cb11ec6151c8e18ca10a821534141933b20464c3c3ad502398b61d04757828301c63cdc811851d2611408e80680a9016606cc3c98faa991b33f46588c8d1ec6153c2a6875b1e7e3ee438185030a4614847154eb799fa32c46468f630a9e153475b8f3f0eb63ee438185030a4614847154eb7996233f47648eb704e2400275bc75b1b161d4c6588cfd1d923d8c8e18bf50a9e3da475b830d06221c0c62d87411ada408c7be87510a3a188c38f4f7d8ea63df4140824f04060d6c62482f3243d33f66588ec919fa188c3a892511ec6153c7ac875b1e3232c47648339067638d267ecf630a9e3d64860854723861d6c6588fb90e0632342a6851d19423b2438f927919fa36ac74b87489eb332c46468f5919de1d6c7dc87031de5328e6518e229eb33d8c8e18f5919961a8c314854f1b261d4c658875b1d923a9c62987411e7e35b49b88751040638b48b6919b1f2248a499d81030a3a349c9c18c7d218d31263a9829f18913d66764854f1ec6151c8e1875b1b261d4c6588ea71eb23e4c63390c320024cec6988c530e823cfc6b685410a9a45b48c8811906223c4c17c8c5d0ea235cc28e8faea32345b465087411e7e323c6258d6d1b261d4c8c88749222235a492f926f1dbe4d4c3a8838724523d5408184d9190e13849c18cae9eb33d8c2a78cb12386314c8b686a31b261d4c3ad8ec91d4e1d0479f8d6d1eb2466c3a88c671c5a48a4081835d1a4d46461b391911a4d32c67b1854723860e8c650c74b0a42377a646c54f1ec6470c6468c531e7e362c3a984fd0a02451c82f8750991b3d8c2a3875b1d923d946c752c787521d62643cc87258e13642708c8d19023282657c4cd19024b1c3af8caf21260d8485e4ca1994232c43af4eb58e7e1d2a8e1d1c30a8e3d8c75a5237a46e1d6a8e1c75b0e7a1d648d18f630a9e153476491c3274e0ce419d8e351e7e39447dc8e370e060e1c28185231c8938d66b68d8b18b61d4c3a08ea706ba0d7c9538e351a4e491c96f8d229c6b1d0495381190622083471a90bea4a71d6413b91311a454e9e3ac91a323863d8c2a78d930ea64e9c62d93bd24a61c0c77953a78eb23b248d1900124a21d442a3854f1ec60a0c13b91312386364c3a98ea706be348c7f892bd06ba2d6c55d9023213226bc9d392a5204e407c5e18bb51f3640649e88a3b23be36a46dd854d0e824afc9238f71238a36e45cc897f1abe261c28e8dfb0e7e269490b89a109b24c244698a73141a38441dd83c31b86410c5048e311a8e40e47e5902f140a354481d8daf205a440480b8d271cd6350c6258deca02f316462f8e351d0d39ae4bf8da91b763dc46dc89871342384495e8dc31c623f2c5028d2722a631ac6348d7912ce460c5518e6b1d122abc82490171c75470e9d387592346151c7b1854f0a82153476491c3239a3ee472190931b2a3cfc79a8c4125da4004928909920463e4c1418c270fee09dc7f886ab1a463cbc3a08113035635349ca8c0318ba42fa6a6c7411fe238d474390bf041e4f22797c7511f6e0efc7978d4d0a3246646428cb91d7d4bb69d3854f0a82151c2a691a31f723654764909306ba390c6208f631e6a3cfc3ac91c306720cec19e83870e8e4de429192ed0ea60aac691932126e61d448978d571a4d4c863a08113254e4c8471a8f071a4d4bb69768cad1c121d0408993211a4e350472d87512366327c8da8709226547362a7875923463d8c38183170ea647347558eb71ca2362c79f5395984e39bc69182b91806437c6cf90be9d571d4c3ac91a31ec6153c764838b070e0d7c800925120463e4c14187511d56187c6c7927d04ee))) (q (ReplayFast.packedGroup 6 0x30043a98e131dfe09dc13f8d2320ce3c44058802f2432453c3a54e5d9e223972683d0bb1a0d420e1559082a46348c43ac4e499c9231dc76951a3a19e368c86052318e9248c48d183a32249468e79c874aa46348c48d183a30e96499c3ad52318e9248c41b0875aa1df04448775231976a1d6c600875324621d2475391351f8a34fc194911306560c9c7648e5f23c62fcc97f8bc3173229cc0ed8523147a3bbc574910f1b5236ec6638cbf26c6127c9ea88d301ae4d248328d6116b636e488a91231abe269c9af8c531f2a28345038741208640e46a3902f1aa240c46be9069229a35dc6df875115761b7431191d11f364b74770833d2032306460e8e27202a1aac6e18f93253e02b4707802b238e050c4bf91a5142a3ab47da8c5722a945363a48cbf19864304982914c9afb076c9a48d7d21fa1cf470387509ddf3bbc3ad52599fd639449c792589ddf1d1477787490eb23ce43a591e725fe0ea476e8741065630043a98d3f22fe4b7c8728d22a72f4e5c7874eef8e8a1d6479c874b065630047548752a29b45347774feb8e8a37a47a98d770eea3fac85752598e8a37a47a9930324b24bfc9d5938aa19b0c348664edda222448c76e52599aee1dd492c4e679cce347a683cc5b1e1d304697f86230d561d6c1958e98980330043a58c110e7e341c6504c018eb63ce46008e251b161c040f092a30a464b4c74692ff25fa39646688748a24b3ce40ed909ca5473ce46008cbf1986331c0f0932f254644943a44e259c4a30061d0875a9c4b389424f87449c4b362c6618cc71c4a300473b87491e1e1d6c8f28c7a9803330c6638cbf224a1d240be8c7b18013c3e88890ae9c7300c471c8f0ea65b1d6419e905d24a24cb2862d11121893a368d5874a9f0b3e143a24f8d92fe4e0288ac987131225fc88a8dc4a3cb3ce465f8cc3198e05f43a4912525fe47927dfd2551a4543166c58cc3198e389465f90c52249486624f85211a0e4b427b0cd8b0e0218847b0510d87521d6297ec74b1986331c65f912525fe46ac97e8758a18b43148574cd786561d62701c6231c0530c62bc8c309e934bfc7a490969863127c6188e9b241d336666c8cd71cd930c6616875b1e72425c97f90790ea634c46188ea6a67f14ac99f92fa9a9347cc6b08dc51c623f2c8259041156233349e58d4915ba2ba4570903d221a48647df520f9e724272858ccbf197a1d1472a90b099d33b6c6748e0d241e39529c2c75906564262689cd812302344c8b553dd93f632344fc52d189c64b447d751978b563ae2751d2d109c54bbe3ad92ef0eb141b64c389a6a5df127c9775165a01a4002977d25725de0eac64680e31b1a45942bc906d1d461d228b2d2ef01c637743a3506d8a5649943a08c630aba41b48b29196a4af0a0c3ac4fa98e023bca809c749191a147424f8ded1b563c948f085331b023e248c0916a9bcf1d1c29593271bcd4cfe646855ca5b335dc86780a8a1b31d1424f908920b243625fccc0317f23a1a6d7c7e30a0940c68188daf25b22aca93ac1e12691374e67892aaa0a34c24707905109c549667f58f189bb72b5c8228ddaa3b34c74816910127964d9c8ec91ad257e406c92c8dd2a30b46148ea8746a4334d9492c4fd19aee3f447ec8502a56b4ad490c51259b164492930d26124e944166c59104a4633ce43a54f1b92d2259c8dd8f1a9957468c79c909ca0f3362c79390909a031d4483a8d0120f14b46684875aa0a334243ad50c98e924bec710850d1b0243229d2c7410eb245bc14281032749342636c8759073e342426784c9098a133482891db1e721d2c19583270e8a37849688d4519561d1c0f0833d246132ae79c832b0e8a378465591a10e964cfc2b285630e9239b41b08f25202541468288759073e132426284cd099e1b848ed86dd1d920cac19387510e8a0a147a091fb1bc23ea43a38d4524ad4f56764832b20b134867fd8d8f1a4139de97f8e7698c714ac63193d49fbf3f7c3a2519f98ba41ea84dc7592136430a9b3cb4f057a2d32977d2ef0eb13e169538f84a0570eec26d4d978942365a6e3c075021a4cdc0d5531b8e8e0d9c1b4931a9bab142c2c78f189e731d6439f92670eb543361ae8f42a4fb1d4c793927ca2a3316c8a8526798224bbc3a2849f24ce4bbc3a28d07194214848668f391eca46ac06b80e11baa1c0c2818d8b0ea60c4428492110e82371c764836f205637849b3918125ee1d248cf93dd247605540a893851f19371e6ea92670a421c0c2818d8b0ea6341c7b28ea71b8e0d843a44dc78a4243346e38e8ca33f1d241938de11e1a4bda6ead2ef0e8a127c9338521219a3ce46ea92ef0e8a341c6508f65233e1d4c61c8f9d216637846bb90bb0e823a1467287471c263ee49ee80ad26764c22672c521219a33948494e138116384a742c35f1d0930e6933919f0ea6148486692ef0e8a341c7b28c390e9216749d18e9f0e8d384e8328f1104fe393e1558e4e9d3f3a7c70990649873499c8cf87530a42433479c8dd525de1d146838ca11eca162474f8e13187246fc6728561212647748158e511aee4f740568e0f1fe6138a61ccf3920ca1d1c6728c391d89384e1558e12a37f4bbc3a28d071baa499c29090cd1e72467c3a991a10b123a7c1b091be9b7f0a146df51bfa37e1d1c7b2909323ba3bbc764832706524ef461791b720ca348c3a083491ca6) (q (ReplayFast.packedGroup 6 0x4094506901f140e40e481b8d47147640bc6a8903109de139c57487531ef625c486787591eda42ec3a088d3093e313476d8e9d1aee14ac056916520ba393c5098fa51cfe35848168db72202268488c8e11268a280c8278d711f5616348c390b51d8212f47028d411a7e39c498386ab1dbe1d4455e8b99242625fc6a44d3fa53e40b488091f327962b8481e8ab11a7e19f469190ad257e181c7e08ad11f964b0c8f651879db610848c34fab9db63eac98b9187810a461c75d4ec7980242ec3a090cf26121d646bb852b1d8e4b64056900121864174071900d228641dc2708f791ae316b420f8faaa3b73fcc3ac8ed523b53fce24f90ff1fe6414276ac3a31801476e76491db0eb1414660087590a3a42ec6bb90510db21b743698dab1c9a1d4437b8ed522de06846b8505198024bbc64690cf0eb2147464887530af242ec3a09051189a3b6c6bb852b1d12138425f84b5097a3c94281850927621d6c6838d6d2302312c6478d811eca4cdc6a090a118624ad483d8103235634949838ddb1d8e41dc8e980ad24d640340da85ad262d376e3ac87f71bb61aac76f835d274a1d428d5cc8f0eb2376c8d5933506ba16b49d28d2724d61d4419c867d18213fce28e8c910ea643fc85d87410a561d647f9850b1b021d6c6ed8dc7185a07348654ff398021d647f990bb0e8243fc086851d19221d4c6bb84e91d0e35b499884f926ba1d443ad8c21266e371c7b68bf91b353a1e7f990bb1aee147464887530e8243fc0868e871de61d6c6ed8f251b8e43c46a18c1506ba349a87fc49f0af2385a8d5cc01185a46ac87f8da099071c0c9a590931b43072c72b4ce7980214ac31186990d36339c76487531d52368436b8d031905368634d86990c46368439890e31afe320c368871d1b55320e64190a319b632e475d8fed1b7e1a048cb4ce798023b243818cff0e321c0499e8da10e62438c6bf90a319b63aec7ee8ce722d54d562bc852b093e4d546838d1323f13b063a3852b0af23b0485a84bd22663ae48484e13a19e384a99dc73d26761d4428e91b0a6773b2c3ac828518023b243ac875b07521cf499d8fd30a3a1c9c37b917521ae1d1a968c49f25a13306660857924d1384e24f8e129d8f3e4c1418ec6a5874a7c96153b1a7623e24281537782324dda814c10302fe4d3a7b6cf6d0eb13efe60090e522fe3efa896d12d25f2348c7f88f5117fe02b29b3d3672051427e6c58c911b5e427c2c792ff1e3138869ac8ce2a7534ea47434f3398021d641d18f32a1e30c9c17c90f0a5c3362c97084ad1c4147068e08744a41b1d1439e8ca71c06483465fcedb189a32fc9d64df58e8a1bdc6fa8f249e2f48f46914f339e663c5a8b0d161250a34ca736cc011e6e07840ef8e6d0e9247fc6f350d798021d641d1833d24a14a7e79c8a7298033ce43a54e9d9db631349b151d182f24dfc7648c8d1b1e462a701cedf1c05326e6628c9a998f331c3a35347a0663542836d25b26c2282c7409039142a281c7bd902512e241b26bdcd7b268d36be6d7850aa0c74cac8314fa18e82348c9538fa09b7f1d249b48ce71d754f4e24f93d2a6fb127c74b933f0e91341e27084bf1b55376e6ed875a9fd741cc2c78fea998f48c46924cbfa50a4722777c2830eb12ff614187589e6314ac3a48f311de13d3e3a88abb25553d5e1d58f3902f238aa9accc5b0dfe4d62671cc5b19c53e968ea8fa50e8d376e79c874b07520cac7534ce39c9a1274710ce211e4a141a862d0c5255e338a6c6cf391b1a1d2a8dccc5b1a6530968f993cb15c24d9c6128c1f0ea62ba48dc9163207a2b6c80e8dc91bb5338e6c59324a3633ef479291b09e2f3c5c671515f8ea6455c8af8f5700863d3a77acef517f23a1c5fe8efc9bb72d7c6ed4e39810e035c0555231a4623ce43a55231a46238e497f8eef197e330c6638d07219e4df2683c75b1dde48c471c80e32246341c3a08cc325fe32fc663937d1aee035c3ac833d03c20e8c69f8f151b7e1d4431191d11d3a30b4673839b073230443558c01183a3e4c74c929f1df602b419486e118ca383c01790d705fe0c0424f851d1ac643848d282c11dfa460c6118c0f1b393a7674e8c019c72038c8918cbf198e4bfc66192311dde4df46bb87591a0e1d041d1833d1a7e3c546df87510c46474479c81e118021d4c9978ea925ba0d847aa8327065233243558f93253e02b43708e0f005e3ebc3ee857909be460c75692f3096e3c946094e9d973238e40718eef246244443ac83a303c20cf469f906b19864bfc65f8cc726fa35dc8918d070e823c546df87511786188c8e88e7b191e35b406b80e118021d4c8658e5722d63a7427484e709ee13ec4d7910f2002426474c80a30dc21aac3928e270d0219f41ca926b1d420c841918d2b190635043ae92b52016003c83e510f9e7229cc91892a5221e36a46dd88d323aa35846dc8d5f255a44544d39217141a407c51d90431a8e26847088a09207240bc6a890311f362ed480c8cc31c724bfc65f8eef198e038c9be8d770eb2448c683874107460cf469f8f151b7e07848358e7b191e2d6c6009363226a0c9c1948de11406157c81d8a151c3a40b488c915322024d146bc8c4f1e363c844bf8d4e9c27160c7ce4ca7997e331c8918ca69c7348c48888eef1a7e448c8d18d070e8238e43a8875b0eb23bbc91891112246468c68387411a7e) (ReplayFast.packedGroup 6 0x300499e90d71d521c0c93e8750a1bf437c15c51099802442437091250a46354c6008f3923c64bfc6c98edb1b163c9c649907922121b848928523093e076c1b090d30732389c5f587011f52188428693010e4a164477d91451f1544266008f3923c64bfc24f81db1b16442479390791b26314c6498edb0e8231841b090d31e820e646148f93275a356c936875098c33ce460092311caa34f476d91e325fe44940ed8c61186e36ec8bc902d1dee369c6f987510062407c83281b106d2459c0ec85911bde4a3a6f9cedf1be540b67c993ad1be61d42630d3c321861d447c98df2a213038c6004e7398023bbc82e51419e72300488691411f264eb47ef8f1d0ea239cc0ef932f06c23a948b48eb30a46027c04d862322121aac630902d0276398a630d10d18c23b2466b8d4706e648241cc8135093e356c8e08e8a98c3443471b8c611d92335c6a3874507320e6c63a849f1ab6440c8e0cedb2381442679c910d22d239447938e371e8631843a98ec919ae351c18687452212127c97891c09ce730048a08f1d275a1d447ef910d0c461cf47398ec919ae36ec3a2849f0dba39dc72892852246483465f87471e524c140ed931b1e8539de6008e7319ae1d1428e9141275a1d4436e8f1d0e7a188c7c9910d1d621ab473b867f0e8e32fc39093b71fb539ce79c91411e3a4eb43a88623199a3f7c7c9910d1ce63ac497f8ea49ce71cf43118e5126564a1473992cf194d45068a08143180245040bc8523221a3fec77b8ec9186e335c6dd874502823ea424f875303be0d848758e69187e3acc3a385791c2e4704859901f25e24ca47d38d23053e3d128a0cf39265d35ee88686230ea249048538ec919ae35ec8a087409b6b3ce47154c5f9cd24002904c74519ae424c62092092002426c1c38e6907060e241c28ff11bd2398c62f8c091b6948266668bb518024a7c3a28cd7267a1d248ef8da9249a424c1ae8c41241207843a38f7b12e22f0c1c78f9b20320e1c84c92510ea230cc1c58b8f071a2d345098c27147627ec691922120662e644bf8d79130e269c90b8a071cfe3d9c91e8de91cc62ffc98188b924d61d0408989af0a3a4a945fe911927322d6c9a288d3258149ae98187510a3a4dca91ecff10e89488669187451fe21d146f48e63031241c2904cf39184e1d1466b8e51213a425429182c71ea2434c7348c3f0e8e48243a08ff1275a398c910875102764dca904c745254e48249bb8d269ea33ce43a2909d2132050c37092510ea2425497f85231f261d247b692531fe234dc7a8923d1cc641cc0c4930318be349c8d28c6507860eec1df86231c061d04355839523d61a54347926b0a16465c85e4e4198021d6c1d08e40998b32f466286230e7a47226d3c3410eb135061a18758987f0ce43ac4e6986761d62666c2770eb1354660083a30eb140ce17a8758998f0be43ac50d3867a1d62723c2f70eb148ee1798758a14f0bec3ac4f7f9efe300261bc3290eb136ee1938758a21b44346004d4786921d627efc27f0eb14eb614287589f4f3e9c3a4517b8a4645ea9edcd8b27b5379e6f38748994f329c9d64d719ae21d1a866d0cd0eb547ae8f58744a447488c3ad50ffa1fe1d12767cecf0eb14f4e2c193d29ec33d843a94c6398c63f7a8b7cc5b22dd384e70987449a13132c68450f398be43ca81bd29f206e351a73cd29f1cf2351a6d8d29f1b62351a6d4cda91b754d1e94f9346a6f74a7c9bd5035a53e40d27b3d29f1ecd3b3e79c8ecea14b1d4c8528c37214d36be90391c11e053ea66c58fa89e571b743118f2aa54342ec62d92a126b23c646d791a11baa48ec72390d2988730043ad874925ea0d848d08f4321aa3d2c85992071886348c2bc8edb189a34f466352c1a53e4b046b08dc51c623f2c8258ab11b824d8450589a5204a281c81c8e7f206635448f98fc5206e351c818875b199a41047348a3b257e0d846918c3f1e85380e701873d194d3e5e7cb8c00a03f35dc86780aca77f1cf49df86a6a4032ed45cc89af254a2d6c9008eb1257e407c7cd8dc320324a746a08c5f18ba369c726529da53e454c94e8d26a05f300479c875b267a3aa4817932e9983127c2bc8749267e3b6c70b852b198213849aa84bf19fe37b48c08d8123b649fc89353019f26495c3554ed7980207840ef8f370a5615e46168387266a3b5c9b49251200212f425c8cd90ea2495c98086aaa05712f48154e0da11e39ec76d8e0d1c5e395264dcf3918024c647b6875b25fe3a943a4852b0af21c0c9a58c83212642f464d92c522220d7c68a933f220e463c2538e0f1a1e1d046ba8e5ca6fb30042bc937ca4df188c7d1926ea05b300479c875b267a3aa4997849f205f1c0c3a985231b16140a80fcbb5253e409c6d48dbb24b626948128a0d203e3a0481b8d47205e35448188a071cfe40b488091f3207e4f2c5cc8abb0ea233e467893cd1f7a445c7cd90191e9e35e45a68b4f0d064762673cc5b0ea233bc8888d6924de3b7c67386aa9bd71d040328deaa3b72ed46008f9b23b63fcc2a18ec90eb23b5485d8741093e14ac28e8ef30a124ec498491811896323c6c08ec7178640649ee828301c64b629eecc011fe63b2424f851d19221d4c754875b0fee42ec3a091db0a864c2464693dd0eb23b5476d91651f260a143558ce70ea14596600929f16b64a944d7902723be36a46dd8c33134a)))) (q (q (ReplayFast.packedGroup 6 0x378c84a874519ae447a939d10d1bc642543a28cd7223e1d1466b8f49221a1474963930302c6142c62d87410eea37a40e690929bc71d1466b910d258e378c0e590929bc7368c79b874519ae44349638de30e8a335c7a4910d258e4c0c0b192731e724d2c89490bd1aba1d027a4d10d1aa63d2479b8f910e8a335c8f0920f27be324c3a3520f8e8a4b1c0e381cb1bd20e043ba8e5122521d029efd3030a3a4b1c79c91290e82044c3ba8509196e4f7a8f0cf910e8a335c8868d531e6e4b1c6f14f919f2247843a34f91a21a324c6a9532398b612ac2854f399ca2390a8f0c49f18c5474e3a393511926434c8e98d52a0fb3cdc8b38d0aa58f147496387450b0641f486791e10e063ce43a98317061a0c44709849f234214ac284874709de46f464990d3264544ee649913a9e734b1c3a290cf1b46364a89dd0d322754b1e28e92c71e721c0c7c88f372766483c5f4917324e52fa63818f3920fa4b1c5f487471f224ecc90a93bb09de46f46c58d6d1e6e483c7f18741232a1c7c31487530e06417c8e987511b4e35047538203269a31249539028a32b2fa4963907d1e721d1c3818f91276648546c58753277613bc8de87ab1e6e483c8ca917b030205fc9a68da718ce4aa49295215a42a3f4478c4f91a7664b1c3818f391f2245cc2814f919f224b1c83e870327762fa43a38f391b161d4c3d58cf3237a46543a392a91f7d46563a3858326a2465486b87509f234b1c83e870327762fa43a38f391f2232646f88d8b0ea633cc8de871f0c46435c3a84df19ca24b1c83e87031fc61d045f487471e72485428184ef2606127c6f88f531a8605fc8ac934d21a21d4c8628d3d25523e127c8cf9125d24b1c83e870317d21d1c79c8d8b0ea63fac679cfe30e8233cc67b93411b564c0c24f8e3d1e7a48927f5cd8b0ea60c441868be90e8e3ce47f59303093e37c47a98d43249d3fae38192c71b161d4c7c8907d1fc61d045f487471e7214249e98f3d1fd62fbc9ce8cdf24a21d44739926ea73b4e7472b53d3991a4f4c2c791a297df4b1c3818fe30e823ce45f7931f1ea52fbe6c5875317d21d1c0bf8da726993e463818be90e8e3ce47e88d812512362c8ac8753185a4ecc753539d985a3a9a9a0cc2d1d4d3c6698c858b1e314d16388870b1a51496679b925920e6071c72b4be9a58e41f43818be90ea614747f18741268a3ce403a917318c614249a08e6309de4e7408187511f224d325f4d2c71e7214748b98c90a58f0c5c3a992c71e72368c7ec8d8f1b16423a83ec7491e7244247548752a277400405390949e733b2466b9058a0f340843a34d899926434c6c4514597d64512697d3b306c234ba8a4d1491d4134963ad8edb189a349483c8f38a4971b8436e93c30ea13ce68848f390e913f9e7018fe70ea21d4c66b874521761d040258317221a3a346149379205a37cc76485791aee4eb4018924b040644ec80f90b320fa05642958be917de0dc497b515799ae1d146268e030ea24eb485d87410062407c39e8c37221a48c487e8e551a72455c3a98f270c42334a8abd0650096080c8ab829f1e1642147938cd2a3674eb43a84fcba4664a7c7e54e47a21a36ec72393c29c930aac9c74f459d2e1d449d6910d22121d4c6bb90bb0e82080c018901f20ca0da414f8f4522e248ac6058e489d2f443474b8ec9186e335c6dd91b30e8e2fac9a491e325fe188c3a386dd0a3a44341b090d31c4e4efc9138cd49c4f0d843a3912517d648c43a2851d07360e6471393051b5e361c9658c0d03b1389e3118c4d1db63b7c71386ab1ca24bc40b48e40a3673a5c66b87451b763b248a086dd0a3a15e487f91b3216644e425f91a11e4a188c82f872522ce0d8499792f502ba14240a98f0d187e3e2a74bd1091d521d4a904cc611e3a02a2884c701221147a629191e923ee4692884d1091d4a4bfc99785232412335c6c58e971aee4a349015209a212335c9048fa8a2131d1424f910d22121d1c2bc91c10a3a42cc8d092431b161c0496992f4a3831c0428e8745093e362c2818ec924134cbc0b4933ca5fb2f0c80c4c01a0323e6a8e8d1d1180130965da8c249eaf3d5c6005275a4ea3002674cce918013ce679c92fc9d1b3ce4746532da65a300271cce391801336666c8c009e633cc46004c3198623002963d2c718014cbe79c932ea24b449460051e39e72478a977d2ef1801427679c909c9d2f3a5c6005349a69230029bcd37918014c3e9878c009de33bc46005345874230028b4cf3922d1460e8c18c009bbb3ce46ee53c1a7823002810cf3920414aa69548c00a5b74b6c600529fa53e4d1299ed33d18014bd697a8c009a8f3ce46ee5357a53e4d5a98cd3191801495692a8c00a56f4adc6004d599ab2300282ed05d180140665da9018a0374a7c80d5041a53e41027ebcfd718014dfe9bf8c009d533aa46004eb39d66300275ecf391d793a9679c8ea49d373a6c6004e2b9e7238aa947c1dd1801459e0ef8c009c3f387c6004df382f63002816c177180149b60708c009853035c6004c6181c630025f5c1db180141e60f58c00992707846004d539e7242729d9c3a11801425e79c9096a09b05e460050959e724252825c3ab18013f2e94f8aaf158a2aac5608add1f8a36c45f6897f20da3f2c9bd904b23e64b5c8208ae1209a4eca884d1090e8a335c79e8d530e813a8e75184d89aa7) (q (ReplayFast.packedGroup 6 0x3db43ad9073228e315c62a8c092442398c1af80751d4e49f43a053b99d624ee2630d1471aa24e146308f1d23d238aa839d073228e1d042538d511cfa4e146298eb30a3a4dcc6498746a0e71d6c83991470c461b746468d511cfa4e148b9851d21263a9c38187531ec21c9464893331a3205a48ba9078a0e735449c2907322e63db41af83611e2e1d242bc9051267d41ce03a8113035641cc6468fa324ca15e43a38d5121ca0d7c78b4fa38a3a3e8c1b087489f47451c36e8075022606ac8398d51270a07341af8f6d1f463c5c2bc92ef0e06326c7218d910a9613647048ff71ae536466a88f6d26fa3c5a6b9ce0f1ae636446158c509e2f1d1c6498f16a5df06ac83981cd185a39f46a891470dba4bbc3118d47191a4e142bc902b26fa152c62684e109b20f0c25c8c890c461b743928ca32122432c6b68d0d1ae64ccc85092b50ea5328e8888ca32575351e97f93191a8e4cd439287471a164b142bc933e9f4730b48a38d51270a3e8c6ac8c9b27ad3e8e97786230dba39f49c28fa3191249bc9058cd31d76152c2a2867d24621a0427084d90e8e0f0c7bc4c9ba5fe3acc6a38c9b0e8d451e3ad91470ea24e146a8851d27861b8492890d30e8e45cc8d28e0f1eda1c0c37b86ff271e1c04849905b18821d4c7f88c3aa28f1d449c28d510a3a4f0c370925121a61d1c8b991a51c1e451c1c38ea71aa214748b98e7d0ea6362c3108c9120de424c747926102d205ac7148d5924ed451e3a893851aa214749e186e124a2434c3a39173234a383c75991471aa23acc6a9851d22e639f43a98d8b0c4241bc648926122da48148b88e28a28f1d449c28d510a3a4f0c370925121a61d1c8b991a51c1e3db48a38c3b1fe20a7c9545147a2e635443a8925121a61d1c73e938518a6451c9be8ea920a21d2261dcd5124a2430c9d680ad1876398c6f4912d181241c26cbcc3b015940865098a151aa239f49c2925524ea434c8108c930a463acc84a8d970ea23efc36e8623277e1d6c66b8f6d20ba3a6404f86ab1bb215e47db874102264d3c0c08d2323ae3f326ecca151cc647ac9818dd89b2f435c66b875a9f7f284c7df874902fa365c7f9ce970eb53efe6a88a1319263acc8108523142a1d6c66b917319221d4c753835f1f7e32347f9937c9cfb1d6c8618e7d19ae3c9c57487531aa239447b6917319323e6c469938512fe2f0c75492a91c8638dc94a90cd20321d2451d8ff10e060c444d791df254a2e646d4851d24963f8c2818509275633bc8c08c4b191e4e9427387511576188c7fa91230d3e1a5c8d68b5b169e358492c8f171ef632dc9be931d1b8a4cd44fd8fbf1ece38c42d6938114263ecc7e54f178e8e49548698f16a4b33e5c92c4e7d8a3a1d6c7288cd7221a38dc7218e7d0ea20e249284e7d8e06188c73e50c39e921d6a733d29f25ad4e169c28cd70eb549de93b8e66a70b1d6c9c2810522e6430c8a0910d1b4636348b48749249635646c7875122da47448c581ab18a61d040178fef17f21d4a7f7d0730c463cdc28e8fef2666362c6c9905726a238342a28e05035e42e25fcd10d1b1e45b40d58ea7252a2fe41c3829f24a640029c2d1730a3a430c3ad9141221a368c3a4924b212e427464887531d4e0e1c9c28e99200244c409e8145199a027c9ac81ab17f20d7c69150c38eb6050c8269173027605042919141221a368c861874924f630d49258fdf19221d4c75393590e82371c5fc835f1a454d663a886231fc60efc9ac8ce324ee316c916870320ea4e5c2f385d722c1368e8869240a58f3544920512b9e921d6a8f8d25b23e244aa638d10d2249430e8868cd721853d267a48ec919ae416291dc751247631c477b4f499e921d24963933c98032e646bc838f18013f8e28e8fe2a0e3430c633907098c7434c6498efc9e933d248868c631ada362c6d192c70ea637e46ff930d0a3a316c3a0911f09d213bc27b91bd251243042c78e1327a63f646118d23254e36cc6f44c23a23e44347a492c718c6362c3a98df91b464a24860858f1c2637fc6118e6924a64002944d30d223e13a427791bd18c613dc7a4910d1ada362c3a98dff0a3a316c6bb90cf25121d147ec8db31a4634f495792310e8e4e643a88e6924a137fe9638dfe9b671d040c08c030e8e4e648d287511c1e36ca7ecd10d258e0aac7214c63a61a368c8868f49258e39ec63190cf255e1d1469e8fd925124a3488f84e909de14748de8fd119224a4c7218f250ea612fc14f82ab1f061d1a631cda31e924b1c6c9908f1bf21d4a986cf49261a318c8868da31b261d4c15592c71c85318e7a4910d1b464b1c6c987531bf2368c860911f0b1e384c6d18d93211e447c27c84f50ea6318c9584dff8ea60d7c6ff52b1a5621d04086911f258e3d24663929727a63d4a94bc74703024a5a631cda3221a3d24963911f261a364c3a98df92562423c8b6874109ee318c8e75297a21a1d1c0bf929725f2348c9228c350ea24d446fe4f499d92335c82c50419476410288fd11f1d92335c82c511fa23e3d248868c6322761d1a663ccc721dd3d2624f911fa23e4c0c28e8f4902c6142c939910d0e8a335c284934b18b61d043ba8de920e6432c6778d81021a35b498887531bc6425497f92c71c86424c7b482ab1882317c69181810e8e15fc0528ea31f420f147824c5fa21a1d1466b835d1cd23d4462f511fa21a) (ReplayFast.packedGroup 6 0x40da9d8d3b122294806801920122294a76801929c9b633f146d850b1a0e642c2765c49f222933a66749114a65b41cc9964f8da0063e326f3cde72229336666c91149e633cc488a50d9a0e64362864d073219136966d291149f6f3edc88a4ef19de24452903d073240d3e7e8398f9ea0d741ac88a5175a2ea44529d7d003275d4f069e0911499c3400c67053dba7b6445294cd07325314bde97b91149fd341cc7f45369a6d24452921d073248544668019118a6af400c9ab52fba0e64bea919d00324653a468398e9098a7314c88a5139a0e644e280dd0032035415682a9114a0b7416c88a5059a0e64162781cf0322293a6e74d91149cab395488a51a1a34244525fac52b2229387e70f91149c93129c88a4e618e5a4452859d07321653e768398f9c9b0b41cc6c24edb9db64452626cc4d2229433e8679114a17742ec88a50bd8a9244527dcc543222949068018a02a12f400c5034f57a006282a825c49f222930c62979114a283160c88a4d538af24452826c7dd2229422683990889beb14f488a4cd58a7e4452995c53b22294aae88a8b5b15761d445e1901925563a74941932b1e7d3ef688a90730c463ef439e8cd5197e37d29dbc75b276e35448268d532282324c3a35141a22a45043a4852b18624edc826904b1eae0c5c6a8909725fe354c79b90ff248236f47dc8751217a13ec3118f3f264a3982618d115276e41348a087491aa248c48888c310e8d3b36766875aa28345043ad510ba22a41cc626910aa76f3d5c9db87030eb645043a4910d1c922fd476490ff24ea1d1a724d3b70eb644343818f571d2641cc88a8f57276e1d6c8a08749221a3d2472487e30dfe1bdc3818ecb21fe14ac7648ca91d4e3a4424f85791c0a492c3a08eaf202649c46638d971a86348c1ae8d2725ce37aa765d11520e61d1c91893b70eb645043a48f57221a3924381849f1d9648448458f9d1d9232a47dc924109aa135c87293510ea2348c311926f1a6e3f5477593191dbe340485e4e498eb630dc7245211a22a46846314ecba22a1d1c7ab90bb0e82420c64990d3230604d484e5083986e3f7c84153b7a76e44343ad53b78a3a4edc97f8ecb24223b248e992410ea2445424f8ff30e92476c9be5211a22a3b2c9db92110e8200bc7ab875b1de6127c8a08d6d0a121d2427784e921fe46f43a38c93213a04ec0a1935d2566439c603907b0ea24ad431190a10e4a3a8486992db07354ace04f8f409d97445490887410e7a1d6c8a087491b4a3b2c95986d90ea21c7c85393ad25714ede9db8f490eb54ede88a92110e823d5c01790951926459c3a387490a5636949db87f7258e4b647778fdf199a43fc69892251f2e33c4256872d25c23b4466f8d8119cd43fe83990fea44b44543ad909522ce1d2464987470a563cdc3a0802f1eae3b246988ea7244a0d741af8d4325ce3c449d48d22a5b3445484a91670e924b6483e52c7a22a41cc96393ad1d924b6490353b78e8e1d6c9db8d171e3e1c8c7bb8751275a4ae268bd1150e921d1c2958f371a2e34a493c8623236635ea9dbd3b70db21d4438f93ad1af5490676492409d9744546d28ecb0e4e134c8ce4f57a22a1d4c7d48f57209a4bfc767875aa097412c6da4f578eb61d4c793904d0c423d5c8fa8cd31956362c79f9325a22a324c3a38579222a33a466c86aaa3eb45043a4875323ea4c9283ed073222a324c3a3857925f61344269907d0e494c9688a93251cf639527e2cfc5200741cc4fc5115a0e61d126dbcdb7222a1d1a81cd03920da282c80189971ac939e67e28db11cf2316451e5073a0e6335c3ad4c638e8e41946315073a0e64e143a3917f1aa243943ad91471cfa45cc3118cc519263c5c82e90d324aa3acc1af8f9307324ee48ad86aa998b147439e91470c461b7483993850e8e45fc6a890e5198a3f7c6918c410e061c7a662d1730e7a4e143a39231228e39f466286230dba41cc8bf8d5121ca400463090c31fe2348c6f48fbb1a7606b43a48fdd1d66493490587210e724562861d1470dba188c39e8d5118823186381871e9883424c6208e42a2e74e143a38d5124e94e169c2917318c14e163ad9073228e354473e93852186354c29191f71cc637a49818c0923d64dcc3a093771d2e32443a98ea7185a0d741af90711a4e30fc7a85373a70a451c8398d512186354c8fb8e632606148c9b951eb8a4647ac9b98740a3ef35448618d530a4642548a3938500ea027c3a091f7077e45cc8d250c3a18641cc6f480750e82451c7a99303270a14749b94d97999a365c80050c3a0e6430c8a3938522e614749b9874100ea1d6c9bb8e631812454c8b3874924fa32443a9897f1ef6477c6d48971130e40844fd89af22324a7c9528a3b1b82269c90b8a071cfe3d9c6a88f6d16b6234c5e18ea718aa0e1c1c6835f180244c45a692bd258149f68b99073228e4e148f587410a3a4dca62cd03914164a946b24c559aa231548988c5898ab1c0c83991471aa20e1c61f8ea718aa49f4604913698b31c0c8b38a3b204241cc4fd8749270a25fc7bd8dc123be36a44b88987134e485c5038e7f1ece3f146d88b5b0eb6451c6a8925121322aec62c8c5722a631546a18c6915462fb45578ac5220a0c5c75389af071a30048369119169a4dec73351058ea649f43a091eb0a3a441262ac75b1f0e4d343a991730a3a324262bcd512132))) (q (q (ReplayFast.packedGroup 6 0x459c6748cd9198644449b48de7190634c467590ab1f5a1aaa6a2cd511d92363c9db90bd1f7235dc9258d450a463f5c9bf8ce90d5242ac7364d459aa21d0482d8d451a22188c31087510ea64eb48fd804b273d34466888720a283450477b90ff0e8d336672a87471aa63cdc8b38ce919b2382c7029327278e4b1435487f7264945069d9875a9def1d6c77b8d53142a477c6d491d52282234c6b08db923e236dc4d39217212e39fc826910b2462324c82c90d31d1a4bfc92b93b726f225fc8018e79268e40c493693ad199a3f7c04d809f01461d4455d8daf1dfa3a2c70186231d3a39546078f9b17864a4480c92bf1a460d7c81c839923ae4c0295fcb99276e25fc8ef8da923aa35846dc91f11b6e269c90b90971cfe434c92b8b5b1d221d0495f818d1806370c51d8fc91b9a3d9c9208aaf209e2b14824929f25ae35e48a981171b763a0c62e9098a4db41646499379205a148c77b8d53209a434c746926d25fe495c748874120ba3d0477d8c372656419476f8c63230636bc6358c0f1db6455c80f8f871a4e00c41ae87510c46356a995cc9320b2417486993791df23bec7a0902d0a463bdc6a98e8d24da4bfc92b8e910e820d7c995920722ae0e6c1cc8c65187a311463a9102988b324c1af8399188a311c61e839b183a4de48168e8d24da3ec40208c751e86349c0ad8d2ca65740e41af8c9326f240b48698e8d24da4bfc92b8e910e824cac6c490552182423c6358d1d1ada487439e839b0732303460e8c3d188a3ec463a8d2d1a4d487681c835f19264de481685231d1a49b497f8ee9243a4efc35382bd07314876310921d21093b7e885923119263e4c82e8edf0ea21d6c61b8e910e8200c4832906b203e481a6adc3991e86356c73a4ef7a0b2324c3ad9379205a148c9db8ef72532434c746926d25fe495c82592431b0a42cc2708f031b1241ac26181311c66026c1af8f2520ba3bec8ab8d27073647f460987f70e4d3bde86986e11dee4eb436e8750a0b3416487f8a15135e4a948ef8da923aa234c6b08db91b6e26847089241209e375c94f904722321474918909f1caa34f48258e910e821d6c7d493b71d4a44943a9897f185249b4841923319c2371495f936512d2259c67a93cd262a348c6848131182e3c946d5829f269a3f3c8b890a1256a3c2a6ebc51d2462427c72a8d3d1aee434c82c90ff142a477c6d491d511a635846dc91f11b6e269c90b90971cfe26bc95289a11c2249048279035204e3d5c7408fc5268e40c4825925716b63a443a08dd7275a00c487e90d7203e3d0471c80a91732022404192ff24da1d6c7d48c371e2a1d4c6e8829f1f7a40448af8bf1223a35e497e873d1a5246047918cd29a532af47d4904b24ae2d6c2818de50a161bfc5e184e91a5230949b791aea5fb4bf47cd50118e82080c808934d181648aa7dece910e821d4c101875b053e0d7c3708c932462495c1108fbd0732311483090112101375e82c90ff142a26bc95290271eae3a048ef8da923aa234c6b08db923e236dc4d39217212e39fc9a389a11c224904827903523e64f2c5709231213e395469e8e9d1f8a40c492b8b5b1d221d043a88abb25224b5c55593b7158225fc56e8dd70eb63ea43a98ae9210640746e48b5f197e3e6c5e190191f873f0c5ae8fc7208a2b5c91c9163208132fe311873d197d41066918c63257e06346709040a13f434c8258c931b5e427c78a875aa13f324c84f90949e573cac3118bc31f360e6c392901922924b548dd93652035427e84f92071b12324c869904b1b5e4bfc936809b1e823bec3ad8d9315d2416487f8a15135e4a948138f571d02477c6d491d511a635846dc91f11b6e269c90b90971cfe4d1c4d08e112482413c81a91f30ea6458c56f903d0ea2324c8258daf010e02247e29031207e0d7c09b897f18d6364c5748753183e481c8ef8da920b2234c6b08db91b6e43fc50a904b135e442c92b8b5b1d221d0428e8e031baa3e6c1cd8399178641cc6b69019181a306c15d8c47188a28ec88c8b990eba405494f8d2d1b864f2c94e509fa40e362464990d3209636bc7488741275a43f47a0875b213e14743a98203053e425497f80951baa35b48b78c0521e64d349175257a4ae48247bf8ec920ba1d1c5fa8d531f3d3dfe7bf9209240e2fd493a8746a41348247bf8e2aa413433c6bb8e910e82482401887510dba433c78e93c11aee482470790370a4646947bf92750e8d3a467488747192635448c292ff1d1946163ad9185197a46e28c2d3b71d2228544bf91df1b52496c3a39231230a3d244698d611b7236dc4d39217212e39e473f8c59268e40c49d98e492176434c79f89af1fc61f8c37f8c5b18a64a948a893230e0638846ea8e511f1a3904274936f240e40d488c8ec926762abc94f925120ba39cc7cd8c9d1fbe4aaa79fce910e8e434c9d98c931c9242ec9bc85231e7e3c546d78dad270d3cfe9d990bb207236b479f50399e4e3b0c3a95003a00640e273cd0031cf131668018c58a6474c8c88a4d899b124452692cd2522293d167a29114a0e741cc7134ed79dae4452736ce6d2229476e8ed9114a543445483992a0997f32fc88a5037893e44527d4cfa922294cee99d91149d3b3a7488a4ec79d8e4452968d2d12229310e8398c43222941b6801906c998344548398cc09b5f41cc6d79114a03f407c88a4fc59f8a) (ReplayFast.packedGroup 6 0xd847db8abb1c8e4ecc9d691fb1bde4bdc82590b39d9242ca7dbcec90e8e3edc6268c31240d3ede97d875b06c24ecc7db8e511e4e3b343a94fb7a5f61d1c8b393b70eb64ecc7eb86dd1aa63edc997930f0c463a9497f8f9b1db61c92997d2fb1a8a1d043ad932f06c24ecc61b8fdf00ee319c6979093185605940b0815b1f0e42fc60a92f49db74bec76487470eb63a9497f8edb1aa643046fa904b216537d697d8df51fe5430676492fb240e43048bc8ef09db74bec7648d5322720d849d991671db634ec32c90b120c643042ea8f311cd23c027cdd2fb1d92351484e8f9b178640643a38d532272188c5ad8f4911a60d849d991670e06424c6dd8c371b1e3b6c32c90b121821aac8d08e1f1e623d1c15f8c6c9b1f4bec6c78a131b6244fc9db897f0e8e3dec6e092ad1eae3a049bd9031134a4d8c7d2900920a635846e78dc5212e372c73f92411ece413c824929f2796374c792509d8eb64bec8b393b3213a148c39e8ecb1aa61d1c92590ed1a7243f43a8524ba5f63b2c6a9874721a6459c9d9909d261e1cf475292ff0a463904728924b277e1a8c7c98ef8a4974bec7648d4522ce4ecc39e8ecb249630dc6dd904d0c461d449d691fb1bde310a925d2fb22ce4ecc84e852306c2492c77490929d973b2497d8ea525fe459c98793b3213a148c1b08ecb0e8e4224626913926ea3f9c84950899d923612765cec91d96422497d90d324623a9497f9167261e4ecc84e8df30a4640b465f91571a6940b697d902d251e4272764d2fb1d921d4c884875a9d934bec7648ea89b1f351451e52fb8e9235166a2904b25f61d1c6c78fa90ea61d6c9db8f4922823544764924b1d221d0464990d720ba434c3a88623279236943819223207e3cca6d2ce910e8245046a88ec924961d6c9db8d8f1926417486990d70ea2188c9e4851d1e9236948ef8725207e3c041af8f32a3bf363c28e8da51d221d048a08d511d92492c3ad93b71926417486990d70ea2188c9e4897f23be36a44d7906d24b64d847ab8fc5254a3d2446991d51ac2269481290971b724ebc9a390311f1a40d48f98db71a8a412c97d8a151f521d4c8418ae924ae2d6c730902f207e4a0c88c8f33253e0d7c8b18ab126ce2b7c81e8f2aa5f7354c97d53c99f2614748258e0f013a4f248d284df1a063a2c26184b7250d40fe6c78fa915d21d6c9db897f23be36a44d7906d254a3d2446991411aa247546b0925b134a409484b8db9275e4d1c7c6903523e6412c764902f1476412494f93cb15c240f45e193611eae3f14818903f21ae1d4431190d3213241747c98c931d221d043a990830a3a492c7b6925725fe027c051809b1982285477e8e8b181e31ac9a692231a463bd460190f3239639449004d8f8eb635148a08d511d92495c7488d8f217a188c5fa8c9320ba434c6ee8eb31f26426404f80a30136423c7588d6d1a96337477e8e8b181e31ac879919f1a4d33766a291411aa23b243ad8d8f17ea324c759908f1ada430466e8d6921a641746ee809b20aa028c04f8fdf1fae3ee485e8623276e492c92b8e911aa63fa47ce902b2606341483d8c5d0e060c5c3928753268a32b46514c5d9aa2434c84c8c5d20ba324c9968e43188239bc86f8d9e97eb35143a38bf51aa6412c7ce4fb9a2823b246a290d70e8e2fd46a9904b1f3942f68a08ec91a8a1d4486b874717ea354c8258f9c9a8b1d6c6a28fa90ea614748a090bd1f7233548678d771aa23b249258e910e824edc841902725fe3e249d88de50e0633fc911918ca04f351428e9141217a3544764924b1f724edc2709027097e12d46f68f252302312c64791db0e7a3b1a813cd45135e477c6d493b712fe41b495290cf11a645046a88edb1f521d4c748874121063e946b08db924b626948129097275e4d1c7c6903523e6409c7ab8fc5206240fc6db8ae9217a3a747648f6d24ae2d6c3a38a152462435c72a875115764a4465f8bc3205e2abc7cd8a3b22322b1480c9357253e2b84555903d15822b7480e8dc916be3f0a6a2d141217a3ee466a8d511d92492c92b8d450e8e48c464990d720ba434c72a8e8d0ea23e4c04d909925fe188c77e8e8b0eb6303c63581371f0e4cb46c78fd71b7a4cf43a986ab09b2138464490a9078612ec9834d458eb645046a88ec92496495c6c78d4519fe340c95b913d1a621d4c310871f214a3f5a698d141217a3ee466a8d511d92492c6988ea71d5233a47598fd719123b1a674d1411f723b6c6a88ec919d23a6a95bd1411a8a340c67f8d511d92363c7dc8edb24ae1fdc95b8ce9214a34c47538e9b9d364b1476b50a5a14a41bc7c48d81264a3a6c6758e54a56f1fdc8a08d451a0633fc6a88ec91b1e4edc85e8fb924963a443a0909d256e3a347eb84d92612138439284bd0972348434c8cbb1d861d4c64586891a493b0e6a88ec91b1e33546bb8f6d0e82420c6988ea71d863aa46918c8906ba4e6c9d6875121460f0c66d8f790d0239529cdcd5118ce4e6c84d4d219d221d048a08fb9217a35449848ec91b1e33548678d771eda495c69093010d56417463380ad215635c464590831d4e3b0c691835d273535168a08d511d92363c92b8e911a8a1fdc79b93b7228242f46a88ec924963f5c82d8cf719f63ee49ed8d311d523c9486453dba28242f46a88ec924964f6c3a94f37a2823ee466a8edb1aa23b2492b8f371926)) (q (ReplayFast.packedGroup 4 0x42748868ec91f521d4a886d10d0eb53b2676492fb0ea24eb4825851d0eb6391c8f193b70e8e2fac86990d718e23d0461b912b0132087c7a28daea2574bec84e8ec90ea244ac9d6851d0eb6478c9db874717d6434c6bb836125fe391c82580ad21fa4a8478a4d779d92412c6bb80951b5d43f63a8912b275a1d6c9db874721a643f428e904b015a40447498f14a76f1d449d6875b1c8e4edc28e8d5325a2383c91d8d4519ee33c436991749a8b3b2484e92fb1a8a412c6a990b3234244e43ad851d1e4a142478692f4a3c74bec76493b723c61d1c6a992d11c1e436284ed2fb1a8a42746a88fb721a6459c3ad83610732451491890931b7630dc8fe8fd71c8230f478a8c731bde3d2c75e8d231a7a395275ecec90eb6424c61b8ebd1aa63612639d2fb22ce434c6a8839b18e631940e090e91c313f5e6a292fb1f6e1d6c1b0914522ce35447eb8703062e3e1c3a990fd2685424e6a292fb213a459c7db90d31aa20d841cd9145212642646328f869d7b4bec6a2909d1aa23edc86991670eb60d841cc839b1d7a36ec781830f02b63ab462390d49e074bec764909d22ce3edc3ad836121a635441cc8e41187a3c5478192069f6f351497d87471aa61d6c1b091671f6e1d4472393b3275a47ec6f792f7209642ca7dbd2fb1a8a459c3a38d530eb6) (ReplayFast.packedGroup 0 0x75b213a4bec8258e96a13b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1102000200000000100022000000000080010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1102000200000000100022000000000080010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1102000200000000100022000000000080010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 127, 169, 173, 188, 225, 241, 248, 252] 0x1102000200000000100022000000000080010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 63 ≠ false
    have hv : Q7.OrbitH7.ext p d 63 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)

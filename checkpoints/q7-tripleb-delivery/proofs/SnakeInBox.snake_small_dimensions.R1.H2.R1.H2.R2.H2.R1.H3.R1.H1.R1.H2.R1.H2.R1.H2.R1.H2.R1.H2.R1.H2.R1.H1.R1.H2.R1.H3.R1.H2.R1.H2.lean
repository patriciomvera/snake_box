import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x85)) (.fork (leaf 0x1722c454889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf25dd256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128820)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120890)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xffdf83ee)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12e8ac)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x138840))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xeadce252)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10c177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b1360)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11d80a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6704e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe75c738c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16a2cc51833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x108e0a264)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdb5af24a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac668cb)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe65c5388)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x101dfc260)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe0dba24c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc3d802fe)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xfbdf025c)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da39471865)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb355f2bc)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x123816)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12681c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1298a2)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108153) (leaf 0xcf597242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x149862))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x109e0c416)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba56d236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x87)) (.fork (leaf 0x1d22e454889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3945a875)) (.fork (leaf 0x16629c51883) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe5dc4250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x130830)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x145683286))) (.fork (.fork (leaf 0x10815d) (leaf 0xe05b924c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12a824)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd259d338)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbf57723a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x6d05a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x110197) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xce595242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda19416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x1035ff3fc)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x19222424809)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12b826)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4346)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10960b414)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbd5732e4)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b235c6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe6dc638a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121812)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12781e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfc5f13e0)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x132834)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a1f41e83b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf95eb25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x122894)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1318b2)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 62, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba354668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe45c124e)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xda1341680d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e460881)) (.fork (leaf 0x1722a452889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10a60d418)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c728e3)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee39c6b8c7)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1101a1) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1288a0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdfdb836e)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb1d5c2b6)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1131a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d88a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6a054)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6b8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe7dc8250)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c45788f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff260)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac578ab)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc658523e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15222414809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xeedd63aa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd5da4246)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10960b264)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdbdb024a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5a034)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be36c678cb)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1025fd260)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc4581300)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf03de)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x107147) (leaf 0x11a804)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x102169) (leaf 0xed5d3254)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x123896)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10760740c)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe95cb252)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x150870))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x131832)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10a60d264)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12589a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe65c5250)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1308b0)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106e06262)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x72064)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129822)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c45788f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x103e00260)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844e891) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc758723e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xfedf625e)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x109e0c264)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108177) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b124a)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbdd742e6)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5d03a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe75c7250)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd4da2246)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1328b4)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12e82c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xea5cd252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd0d9a244)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x105603262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x2023846e8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8c5)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe45c1380)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf1ddc256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6e7cd8b629fff3e6c5b04ffd9f362d7a7fdcf9b16b93fe67cd8b5a9fef3ebc5a94f9d9f3a2c0a7facf9d16013fce7ce8afe9fe33e7457e4fa99f522b8a7d1cfa315a53fbe7d18ad09f4b3e945624f999f4a2b0a7cacab51f2a3e645534fed9f2a2a8a7f5c9810e153fa64c085609fcf26142694fe5930609a27f1c98302393f864bf81109fbf260c0404fdd92fe01d27edc97f007d3f6640a89949faf098c38489969fab26543ff8a4b10053f4e39088969fa326543cb8fcf904a1ff27e6c5690bf53f2e2ff85550b913f26296852f13493f1e7ba84b10f2212927e2c0d9130d3f0e6468723191d3f066378f7918e13efe5b2855d16cd3ef64c38991008a0afc72d80d89f77263411b85730cdd394e4c380d51ca6036a7dcc07100d93ede43288671ed93ed64c485cb0b921d7c238828e9f6705ac2e54e598522396414c4f8f9312172450785c69f232b6c56e8f9f8976262a7cdcb571eee2d627cbcb750aea2dda7c9cb6513ae2d9a7d0cb9117263e9e0a0859113113eb65c18f7f17093ec65a18b4113a22c627d7cb071f5e3eac7ce8b3d1f622bcc5818b131f5e3e747d48b3d1f622cfc5928b2716322c3c5808fad15e13ec65978b2d15d227245754faf9f5e3ec47ce8b051f562bdc7d38ae71f462b647d08f931f2e3e6c7cf8f911f1e38bc7168a689f1f3e3c53b4f919f222a127cfcf9f151d3e6e7cd8a9c9f2f3e5c5564f939f262af27d0cfa115953ec65838b169f5f3e747d58fa916522cac58c8b0716262c0c57a8fad95c62b6c4e28adc9f2b3e545488f7315253e567ca8a949f3b2be47be8afa9f573ea47d38ae49f533ea47d58f9d1f323e5455b8ab915622a945538aa1152a3b945494fab9f4a2b1a7d4cfa315a93e9e7d38fa51f422b227d3cfa315ad3e9655f8f7b15813e8e5668f75159d3e867c98f9d15753e4e7cb8f9315553e5e7cd8f9715353e6e7cf8f9b15193e7e7cf8fa11c5a38ac5334fa19f1e29d27cfcf9115053e767c98f9915513e4e7cb8f9315313e5e7cd8f9715153e6e7cd8f9d1c5638a45324f9d9f1e29ca7cdcf9115013e667c98f95152d3e4e7cb8f9315113e5e7cb8f991c52389c5314f999f1e29c27cbcf9114fd3e567c98a871f2a3e5c7128e2314bd3e5e7c78a6c9f2b3e4453d4f939f263e547138e2514c13e567c78a6e9f2729f47c8c98314f13e3e4bf8a6a9f1b0024506800a9f170024505800a9f130024504800a9f0f0024503800a9f0b0024500800a9f0700244f8800a9f0300144da80069eff00144d980069efb00144d880069ef700144d780069ef300044d680029eef00044d580029eeb00044d480029ee700044d380029ee326144c089a09edf260c4bf899e9edb26044c2899c9ed725fc4c1899a9ed3002c4be80089ecf002c4bd80089ecb25dc0054f6392ea002a7b0c97100153d7e4b7800a9ebb25b40054f5b92ce002a7acc96500153d5e48a800a9eab244c0054f539222002a7a8c83f00153d3e41e800a9e9b20ec0054f4b8e6e001a7a4c735000d3d1e39980069e8b1cc40034f438e5e001a7a0c72d000d3cfe39580069e7b1ca40034f3b8e4e001a79cc725000d3cde37b80029e6b1bd40014f338de6000a798c6f100053cbe377800a9e5b1bb40054f2b8dd6002a794c585000d3c9e2c180069e4b16040034f238afe001a790c57d000d3c7e2bd80069e3b15e40034f1b8aee001a78cc54700053c5e2a280029e2b139c0034f1389ca001a788c4e3000d3c3e27080069e1b137c0034f0b89ba001a784c4db000d3c1e26c80069e0b135c0034f038946000a780c4a100053bfe24f80029dfb12740014efb8932001a77cc497000d3bde24a80069deb124c0034ef38922001a778c48f000d3bbe24680069ddb122c0034eeb8912001a774c487000d3b9e22d80029dcb11640014ee3800e115c0024ee1800e11540024edf800e114c0024edd800e11440024edb800e113c0024ed9800e11340024ed78006112c0004ed5800611240004ed38006111c0004ed1800611140004ecf8006110c0004ecd800611040004ecb801210fc0054ec9801210f40054ec7801210ec0054ec5886e0022761c43500113b0621980089d7f106c0044ebd8832002275dc41700113ae620a80089d6f104c0044eb587760022759c3b900113ac61db80089d5f0cbc0044ead865a0022755c27700093aa613a80049d4f09cc0024ea584e20012751c26f00093a8613680049d3f09340004e9d8496000274dc24900013a6612380009d2f090c0044e9584820022749c23f00113a4609780049d1f04b40024e8d82560012745c12900093a2609380049d0f04940024e8582460012741c10100013a0607f80009cff03f40004e7d81f6000273dc097000939e604a80049cef024c0024e7581220012739c08f000939c604680049cdf022c0024e6d81120012735c087000939a604280049ccf01ac0004e6580d20002731c0670001398603280009cbf018c0004e5d80be001272dc05d0009396602d80049caf01640024e5580ae0012729c0550009394602980049c9f00a40004e4d804e0002725c025000139260028023000d391e0028021000d3916002801f000d390e002801d000d3906002801b000d38fe0028019000d38f60008017000538ee0008015000538e60008013000538de0008011000538d6000800f000538ce000800d0005) (ReplayFast.packedGroup 6 0x3e8c7d291bf1f29470e7c88ae0a38346ac57751bfa37e261c5588483155d46fe5579133156146f66308f8318c546ee64d8f81193946e64ca8ca90eae32aa8bcc9951ac620ac6b04fa99f5245e44cb8dc711de37227d4c9891b8e0e946e451799b8e0e846e450b7a16e37c48b58deea16f265c85b8df122f237ba85bd0b7133146de7088f8b1c253eae70c8f8d1c353e767fa8b151f3a46ac7d58af29feb3fd48db8f911f5146de8d58af09f432e447d0898f0b622e4a8dac1c1131946ce4ca907f1eda1d243fe51b1931624c48d7c55b0cb546b64c685730da219d28d5cae920ea2baa8d4cb41168614ec29a8f70a34f336c6778cf119c2338c66a89fd199546962308500a3473dc48d0cf7d1edd467e23485caa33b15a42fc519ba2f224641f651938ef2464a8ccc6611315465e2ad8660a32b369c1ae8da8a3271dfc7b8519191ca23528c7c46108b946362ba90750cd607028c5c5f71e363bec7b85189932e21fc51f8880a30f1ebc4c951858cb2262a78dc5f31e3617da8c1c2d1059a3dba8c0cc1718321a444c5517f9332247c5288924a2fb07244c6517b91a228cc46c517987f645ac4cb517787d226628bac6d70a2945ce4cc895110ae247a8b8c84f10a23db28b7c5c513113e9e7d3859b131d45b63c98994a2d725144c55169930e14648aa91678a4a3dc2754c2991cb2265c1ab834f1d523a347b75165925e265a751cea31edd458e1c483911345458639087d8a2bf1d2c3a88f6ca2bb02840518f6aa2b70d0419f8f6aa2b3264415e82c1137e20dc4c3515793261ed451f87b6a2ab261c28c8f070a29454e80d8292a2a3081410789ef0d49453e3d88992a29b0fe419983eea29721ec4cb508d8fb242343e75149900626528a3c8e911ca23ac4cb825f05214516356898aa28714dc29c89a4a28322ac45388a511523dc4298913f8a66269289ecda7115a36a289dc7f50fee3dc289cc993204a1ec47eb8feaa26f263c11991358266415a899c051090a2642898c9950f4a1ff2897cc1703b63062896cd070f4e3422895c53d0a7e269283fc7a520fd44a639f8f6ca16f37bc6f890b7126a264a893c5fb142617e2892c6b50d39448e3f987ed1ee1448645788b51349447e42d88591ed9447615d8990a20720bc881511b97962f8288cc58920b9445e29385292195445638f91138fb228743e9511181ba261a887c7b913253bfe2648eff20a94226390890b211144363ec8a1f0fad442e102898ea2130d8c4d151079136290444f5105930e08cc06f51038dd225e2880c56f112d43fe6ed8f871bb943f6484871921fa2692869c995102e434a87ec7eb0fb143ee4f38204a1f3261c11680dea11b3c2c84650f7931e08ac85050f586660fb2879cda71b5222e445d8f70a1e3261c877c23901bd43b606f8986a1d720a482a50e98dbe1b8c7e250e7930e271c06c50e58b1e235283ad075099e261a871cd051a3143866b68f851add437e48288daa1a337ec86850dd930e08cc06c50db93fe0faa86cc6771319435e19983e4a1ab0ed413550d3932a1cec84d50b3a1663812868d0b31c05433e45388a5134943362c4856f20c9432e4a789491349432628d8a130a39431e4c681b5131619f433b4f1f9312171478f85c2a18b226452e889ca187166446b50ada15a2632860c5571ee142fe3138548a157257485550bd876a048285dc6010bf542e63008605134942de6f784011be142d63f789a4a16737fc7c48e00a16318f431d8f6ca15f413c48f50ad92a642ae2b9866ca13b1e7c84e50a9930e13b428d50a78b1e263c35a86d70d3d42962cc88d6a14720943eb50a1931e06a4842509f8b1e236a84ec79d1ed9426e4ca882d100142667888f211ee1425e2f98a2d0be93f963918fe4a12b3c4c7b850939312170c51685c0a1231c6c3b2508f86a627dc1aa508d9e963dc2845cc1703a23062844c9910ece29143b2506d8d6a41b2843c207131d40fe81f8992a10b080c4c75083932a1e5c4128806a1031b5c34f507f8f463db283ec73d11a541ee3a188d2a0f30afc4c850779f12107283ac07f09a22632839c98f04660832838c20d131d41be1f38998a0db205c2804fdf931a13447ef506b931211bc47485c2a0d309fc13d8f6aa0770a0c81d50678f9e3cf43ea50659eee18bc2a78548a0c724cc4905061931a04640e4505f8c2a186481e505d8ade17ca82dcf770a9e16542a450598e3e1f3a82bc20d13d6081a82ac7d714861f52829c589206d41463b48a410ed9413e42f88611ed941363ba87731ee1412e4c7842b0362054c10150499e6e3db44318861109226644cb83f907c9411e4108827134941162038963131940f63ef903ca087204440589a4a083253438c88b5113140fe81287b5207b1f8c7b8503b85023daa81cc07d038140de2b788610a9140d62fe8a290bed40ce1998343132e250c816503181c2038c7b7502f928e24cc1f5502d8e0a40ae454887ca0531e143c48f6ca04f1dac4c8502593261ec47a187b4a047094c148502185aa0b4c7b54fcf932a1e0c7e7501f8656265480ec7831005406e16182c91edd40667108e309f833f0463d50179f8231e280acfc118ed404e7e08c74a0233f046394fad9f5a2e3a807cfad171940367d68b8aa0173eb45c450099f5a2e1a7cbcf971701401e7cb8b7ea00b3e5c5be50039f2e2dea800cf9716f1)) (q (ReplayFast.packedGroup 6 0x40647d491b71c293ea67d58e1ca1ff43fc6ec8fa91b9d43fe87f8de2a37f46fc6eb8fa91b9946fe87f8de09fdb3fb46ea8fa91b953fb687f8dde9f333e648bc8d6a9f3343846bb4fef9fde45e46b44fefa1c235d27c8cf9122f235927c8d0e11ae13fee7fd8f911f8632627c8d1bb194d3fee8dc8cb4a007400c7fd8fc3192d3fee8dd8ca4a00746e46595005a00a400c7e18c94a00746ec6515005a37232c2806d00d200a3f0c6495005a3763282806d1b9195d3f067e0900d23f2317a806d1bd18d9405e80b900d23f23172806d1bd18d5405680a900d23f2316a806d1bd18d1404e809900d23f23162806d1bd18cd402e805900d1ffa2db4802500b9f422e628d5d1ab2016400c7fd8b6aa3573e845cb4ff19fe246ac7c88fef1f323fb48df530f8abe262a986c3391096265a985c8550aa618bc93e5309906e261c1958833132143f647c90fc9d473de414c8e591d46093a983c40722c14c167bb81470236040a981cf790e921c7437c5301931e04fc8e852ff8632264c19089950f061ed2881cf75095612928cec5ff233941f6474907ca3cb24c44cb8937126647941ab519f9312180c8cf51419eea026c03e806ca3bf24c48ef50f593320fe487a518f9ee6463a8a1c8a5114e450c8a04f8d9f1a440a844d0891321431e0d490c6a5fb237c47a88d49f973f2c4c452fb84fa0a147e889909f7708b47dd50379eee40da829cf7720a54be63148fc6a5ef140c50c8508a5eb263c88589df04114bce4c5866314361982978c99907da27ac1f350e7a1ce4442847d08f132d433643090cca5df3df404c52ed87d62662975c3e313314ba61f68998a5cf19d44c652e58ce22632971c65f13154b8632e898aa5bf198c4c552dd8ce6263296dc66f13194b662e58988a5af0be44c952d59ef21be2969cf87122d4b4643e8996a59f3e244b452cd9f021ce2965c76513213e2e7c58430a5931a844c752c78d3a263a962cf7d09d14b0e3db8992a5831ecc4c94fe7a0ea3f9a7f1c5751fc54afe7bc824ea57b1ed44c952bb9ef6126a7c2cf85108141468288990a5731dbc4c852b78ed2264295ac80713294ace3ff8994a56320044ca52af869e265a956cf7702054aae17b8992a5530bec4c952a785fa264a952c30113254a8e7c28330a5430bfc4c9529f9efe161a94ecf7500d94a6e7b9802aa53320144ca52979f0209e294ac357132d4a4e1a68996a5230d4c4cb528f86a2265a946c355132d4a2e7c383bca51305ec4c4528782ea2622942cf7b00c14a0e0b88988a50305dc4c4527f82f2262293ecf770a9149ee0e1898ca4f307144c652779f06091293ac1c7131949ce3fe8994a4e321fc4cb526f9102265a936c5c7131149ae2e48988a4d3170c4c452679106265a932cf8b12e5498e1608990a4c30ae44c8525f924a266292ecf8d12f1496e48f8998a4b31a8c4c752578cb6262a92ac879132d494e4938998a4a3248c4cc524f92422662926c0d7130d492e06a8986a4930f944cc52478412263a922c20b131d415e82b898ea487146c4c352419eea129291fc51f130d48f628a8986a47714744c352398a2e261a91bc519130d48d634f898ea4671a6c4c752319f1a10e28e1c9890b1e23a42e34fa39eee18c40d485490ada26327fecffd1f462d2c7d88b4116862d342958b2f16662c7458391c29f473e8c9188fa3160e470c58f8b091fe246ac7c88fef1f3246fc7f68a9f13762a82918cb19163a2c1c8e1522f845a083a916cd31224634ca915c98f0d3a28c43505229931612e4499855d0cb5489e0b989889fab26544098fd4a44b0a1c1448f6aa4471abc25c8504a44326543fe8a472291487e5e28607178d48761c683a111fe430a90dc3371ed5486606d89869f9b17fc7e64f1ba06a3c6c3018f70a42f23fc46b8a49119d46fe8df8ab2a16f42dc6fa5215a16e37ca7d1cfa316713e467c88adea35746ac576521391ea235a72ec0371cba0a4a908c98b096e483e4c5867f0cbd48366e889011ba5482e67082cb19c5482660b86831831481e4c5867d0aaa198a902cd310fca34ca901d1d31056144c06b5201932a1ffc798914ea3ff0a447528292a3fb18440cf8f7123f73e047b751f998aa474c62951f7984a309c60b8c19181a27b460251f599c21ddc67151f38cda26328f8c815101e09f414851ef8dae1a6a8f6c6ad0d3947ae1d8890d132147a614c89b90529479e12f82f8a3cb097c4c951e38da226328f0c92d125626928efc997126624dc4c9825f069d47764ca90432291476e3f087dd134947664cb825f07f20d3a8ebc3af026e0e128eac5950b3a3db28e9c6db131e08c411b898d0dce261a8e8c98f042a442a8e7c98f042a08148e6c1b303623daa8e5c4cd0a2947262b985f2a38f23fc82e51c586161f944c94f95857a26427d7c5ad0b5e3db27fbc99706660e341a74ff59ee611727cec5a90b423db27cdc98b0cc6289432f4f978aa6196a7d6c7910f1a3db27c9c9951002293c3fe51c1a3823e4c7d68f971ffe2dcc7cd8f9d160e3fd45878ff71f622c827cecff71f623e745928b3b1f5e2d527c9cfa1173947065d88baf23822e7c7c98ba0a3833ffc5b79007201e3e967d08b9a9fff3ffc7d28fa3167647047ce8b269f4b2d447d18b37165a2cbc5a78b4313a62d027d1d1c116462c1c8e1cff3161547067f98ff516213fce7f991c12386) (q (ReplayFast.packedGroup 6 0x49f2a25c57311fe4724a24ceed0bf550fe33d943ea88f12044c354458ab626228cbc2151312086c8cb898aa88749f47b65441930e08cc925543f8d022692a1ecd291a7950ee69e8d4ca87331f49ee8c7ea86f263c119943582964212a19c267257d50c64c887150fb23d1c95c542f845a4282a16ceb1134550ae4c8904d1ee21c5495c4ef3a4d23bcc935542991be239c4d25427a3aa2342a12c4cb23e5470e8e19423944245baa10cd8f283f367c6d8541d8e4223f495c541ba38a3dbaa0cd35d264a42cc994900f21a23ff2a0ad415131d505e481925ca82b085489b50c7835226349fe8a1f218d504e38d86ff109e4b52a08c67f1ee1503e474940d8b1e23fc469540b8b1216347b6540997ee3032a03c4b1248142262409088a12b261c26687d520ce42549215403930e20c4a015405a07a3dc438a87d8a807261c2668481247950062569240a7ff263c84289dd248d4ff64c685670cfa4b9a9fdc46b0a4a141a9ddc99711c6210c9dd53f9930e148c2619242a18f06a4863898ca7ef264c3838943229d4fd62649240a7e70e9c1c253f1903611bc9f7c4b90d7a14029f6c58f0b5647444c453eb931e084c1129056a7d3263c1098223248d431e2b390c6a7cf100c4d153e5931a15cc266895d23e54f4635a93d0a2d7251c8b58992a7c73be477a8502a333495c7879198a7c3148c2598504a777265c9d593baa75f4ebc4c653df8d5a4f0c35253dd9fae09844c953db901a206486753d9872a00e414853d7a4f6276493c53d59eda4f147fa53d38d5a4f462c586a4a74b0fe49d253cf93124a1c4ea9288a79b26248ff938d250d4f2e26085230a414f2648591c8a78f118c7fa53c58b46167c7b6518b82763daa95bd2cb256e3cec8c553c38b2e164c7b653c18b4a241446753bf852627d414b53bd9ee2413438b92b8a777265c933926f0e064ee62ac8f70a76f49bc7a2914aa76b211c4248f6ca7671bfc96a53b18d5a166435253af898219fc9d6d0d914564b72981c84726054eae45488ab1ee14ea60a5813713123e9c89253a7a3a608ac96453a5a2d6493a9d1c59911ca236a981c7012605486e19a921aa7434d94479539f84a64afa9cec10d24fd4e6e0d781ad1ed54e66018938aa72f095c95f5395a3a608ac919539384aa3dac084833d035a4e4608d92aca71f4a0c4ed9226a71b062c0c78f6ea717097c1cf8290a7130cf49c3c3f907dd4e1611582150266083a8b5d16b0802265a9c1c989006e063c9405381933224bc426924ea6ff00bc0a7929aa6fb214c42a8f6ca6f726549bcc75524e53cd640a831b13253cce7998f35112d4dde4c7858b0d5a49627f6cdab1fd94dd66c48d9ca6e736246cc4f919afa35647c853719a6a351a9b7cd0d1a4d4db66868d20a627339c67e531b997633428ddccbb19ad46f68de91baa0233074619500d983a30e2809d31118113f0e5f98c08a3f32fcc6074ff99ff22f827d0cfa117794c765d28bbca63f3e845db5321974a2eda991d1b9264634da8dcd1b92642348a8dcd1b9263e343a8dcd1b9263a33fa8dcd1b923f233a28dcd1b91f86334a8dcd1b9202640348088c84a37346e465e5013a632404c98d8c4aa6334c5c98c8c34a62f4c5498b8c1ea62b4c4498a8c0aa6234c449898bf4a6233fe49888be29ff340047fc8bcca0033e848008bb89f733dd471c90211f713e868048fa1174d47b60a5898f026e05448f68988a6d738d47198f73009641a401553699eea028403881a700d9468e168877d0f020b348d151fd8c1a065c8fe50bf8b3e21247bb856f0aa642fa9b3c79f095a3dd431984c909494d9641c870ea6c7243c2b1536192d6150a9afc96b09a942de11e8082a36f103403b4fa9885e068a7f9c42d06d53ffe7ff8ff2a3573ffc59991ab1f522d22804cfff201246dc59a50ffa1fe42da993d327216d4cae87f932aa6bb4c9c995535b9b4a36da9accda31b6d4d5e6d28db4a6ab368c6da53539b0636529a8cd831b254d3e6a88f98a69b34bc6a1534b9a5a350a9a4cd2f1a814d1e6968d40a68b341468d534399ba33ca9a0ccdf19e54cfe66f8cf4a67b3fec6634fc1987e3f0299dcc411f814ce660a8c28a66f3054615533597d22ffa999cbeb180147068e08bd8a66347045eb4ff3966640227ffcfff1fe62c327ffcb09163d406670490189ffb381c80c50079c123832807ce071c194cbe9978bc09f4b4cbc5df51c1a65e47045e1500ba0162ea2997d32f1f4a403c8038ffd1ffe2dc2997d00b17594cb68058baaa033382c80c50b39bfa42ca85bcded216d4cae6f590b6a42b37a490a53299bce485287fcdc521fd4c9e6e190fea37f37048df53259b7e46fa7f6cdbd1fd945e66dd8fec9f33357c7cc4fef9aba3fba870cd5b21c245e46b350e1a1c235ca991cd1f2643342c98fccfb263b33948fccccf1f8746e465c4ffb99163fea801cc89200540166439004a377320c80651b9a02246e48dd8c811f8632428ddd1bb193d46e68dc8cac9f8331447e05017989e405a80acc4d202946f66249012a0234c6c80891bd188e47e462b51bda37a319298dcc312633306c98bcc07262b2fc4989cbdf26232f247fccbb520033e845d15009968e46aa7d0cfa91f4240248008b69168a3fe27d0cfa117293ea659891b796122c6a7f8caa11fe13eae54f8ff0a03340647d591b71c2d3eae7d58e1ea033) (ReplayFast.packedGroup 6 0x265aac3c8a11452226aac2c04521cd560e80d8294ab031abc25c8500aaff26241ca9572aafb447483c91eb0e46225aabdc6ad27864b1aabcc62b126624a2abbd2d11446499aabac62b131555ce01c9226a2a709f48a955719266495aab7cf7b1ee155b64cb825f1d5155ae38f92d4aad324c4494527b931a49d44e3927aaacf013c4c35565902e4acaab1c31927b14ece39f93b2aac30c64aa0555d932a49cc9bd955caabf23fca4d555d8ea642c2a4dc7432935556e47488daa2c320948b055598b164202aabd07f12514dde9bb898eaaab4f6c2829265228541b6237906caaa72114aa8c95112514dde3689376aa9f2624aa49280aa9b1ab43599286aa973f14735924aaa93043c9878996aa8f332c4c88ceb19da47d465b931aa38347040d5898caa8b0e1c9f95543978a2f1c0cb819f1edd459e2919166aa83097c1c68290aa7f489c7449286aa7b205c958553b84b20a62a9cc481246d54de07280e7134554d67558f6eaa6726241c689970ab623bc93455319312156c4729268aa5f1b5c9e9552b8e9a54aa86bc99907f2435a857c99912a642baa96c28f13f60a5aa95c82d24e53e4679a930925694d3e6d893252651520e4c989331fad52764c9949d258148369069482a8334834a0c5327a41a4c9aa6ad4d5269d3eae7d594d51f213fb69068feca2f348348bc50e1a9aa4382996cff1265946f6a1c91bca00b50e480253179fe2535c98b8c38a00750e4801533da8724cf27d2cff11f49402e7f8900a9f43535c7f88fa0a65f3fc499750139fe2535c80953159fe2535c98a51b9a9ae50e47f891b8a63f535c7f8931ea6333fc4a6b9318aa53535c7f8931718653fe67f894d71ff140067f894d7200140267f894d720113ffe7f894d71ffd4c467f894d72622303a99ad33126694cce9989332a6bb48349ae50ffa41a43fa995d20d265546fe90691bea64b483499253539f564d4a9a8cfab26a13fbea6a8fee9f3353546a98f98aa4f3eac6bf55259f563602a91c9950f4a49caa90c6af2a19547e0a281491ed547be8f7898eaa3b16a49e3551b82a605547b55519a3ee2fb45fb551791ba23844d25515930e3b7423b9168aa0f26248cf84690c06541aa89c68f0d163dc2a88c74d13213cce31a86370da215cc7998f6d278a3b9c8e4550fa9d64a8c4d1550d8dae1694352550ba58228f495e550993124b64a83ca2322dd468e67091a319c5541646592c6a93f204ca4f5503805e4efaa80c9910902242c96554ff859200d414b54fd968614ac5a054fb931e052ca7cc22b248953de78387d4a9eb1af493454f3931e08b404f9246a9e3535c7f89001243e446aa77c813256553b64c78215027e41c2a75c2c5058e268aa74c8251011539e311862b131a06ac1159070a9cb26449058ceea9c73eaca6a8d87199a26446608cd519e2340c68a8d291a7a35347f78d811b1e537c6c58d7f21c2352469c8d251a223404a70d20b19d5537e9068da129024d6c995932529bb42cc99490d129a5536e96d8a3523e5441e8838721219e241c44b51c18c4a262aa68c8e311b15366380914aa6633fc499894d917663efca6891c0a9b33e948e04fbfa8e62e7a7d5cd7910ba35ea7f8cb651fe22d945b38fab1f7e262a7d5c10f13113fc64cb930f16cd535ea6b8ff108e23eaaa6bc9891f5600f47f854d59aae524c6aa54d39c1e4062a68d00b265d533e2639240a8af263c04f823328ad53362c78988a997027c09e94b2a993264441692b6a98f487c5d054c58436511492b54c3827a52a27a3cf3b1e8e1f5a7a1cf431e721f5aa60c14b029a23429cec18b273950564c7809f282952fe4a98857125152f67b68f9d297711ec7fa548da91a227aa5ccf6d0aa63e744c58f6d22e23e8aa12c98d289615cca128f9ca3872624301858f238552de7b6911f0ae2416aa5ac0b701624b5aa59c04b295152c64268928a95f25544b192e8a95b26643cb94a4a95726247b691d50a9e3bcaa54c02d253548e67768ef72471529e772923ca487490c775923ca94b26644aa9250a7f7149423593fb2947285c28154a18a4e14a44d24fd793263f5ca4fc4b9229d527650c910ea56f264448284811f3a4adaa4dc8e9213d52664c488ed0ab6424aa4bc3a1132d52564c8890509024b2a8ccc98b0d7a153c8cc4f21a4ae3c8497154938636207c4c9549180624a6aa47ceab1deb0c447b74ef99df23bd427f548d9e7e225aa45c98f042a04fc8435489870e268aa1ac98f045650d2785c5ff1ee150c63e794310fb23c2c7b8548792aa521626687cea90736849ad9419290336cc6cb8d9aa8ff1bec96a51ab873a0ffc7c54fb19a22349469c4fff9ffe3ec48d5547d9262262aa3dc0732719511610a9445131551e66759477997e3352a3acbc50c2e2f1aa39cbc503262f1aa38c9891ede4e3401993cea8df50a48b7541da83a2642a36cef31ee151ae2b4889f1e4e17eaa34c7e309861f52a33cd8b1b3549b648e88d0a847508c9365449a39215cca245465978a18445e3546397de2fdaa30c98d0ace17ec79290d8a5cf26342b392e71e4a17eaa2fcf091ee144ee698913b1a653c167858f0525793c3e78a8f0f2579517610d8215131223a47e5545b834a069c7b5545980f64bbaa2bc98f042a04cc8435455978a18345e354538fb23c2c3e75451982e1a2c60c544f8432084c4d1544d8a96)))) (q (q (ReplayFast.packedGroup 6 0x20a44c88987014a027c053881322c6029c052898b2382204c3c1827d25665a040d491cd22b62634a1994af0ae623fc4648896ad03266449988c9249d458eb3f916303ca262c25c89330d86140428287bb1de209f4b40921b261a26249f89684ad03265cb3c87051ee21564b4082eb05ce5984785839511de163c7c7568193120e54b405163a03a0b74173830d05da0bacb4189951052261c4e787831cde39e44c59309104a20a44c88987249a029404f80a72cfe204c4a8916302a604fca8d922513124fc49f784712cc20a5c1b782a5257d458e9229579119256dab45c995104a20a44c88987243257b48888227046a2634025968b03de07748b181b3294a262a8b1d163244a06c4a52898aa2c7458c40991c10f064594a4489972cf2262a8b2cf8b13464fcc8ad921b13324594a56568b93162654412899104fa4c244ca88292bda26344128991130e4444025929d2cfe188c499895524321e0cb458987046a089c0ef90ad126652c2856c99724365514a44930d13464abc4c4821d24515a2e40984b90f765a2ca58898d046a089c8e9899729123e2c94a8573215a268c1ae87cb11fe43128b1c27d22c63e2cb2b5681807a0a42986d5450422085c1c789a307560e12b42c4712a815a0e9848e7b1cde39e4722842b085226544cc8783104a20a44c889872d0607dc4e7898b2d0a2544926893322fa49e4929804f08164c342078845217a265cb408fe2ad0726647378e792bda26344c589552d05542675989a2ad174c34499915b2436265c382968b027e0dbc4c496611f4e1af4a84568ba2165a26315924eaa133c2ca845687814a4a72b42c42b13322544b41c9330c464942b40c38d1cfa4abab3fc99922b64922b3ec99908564922b3cc4b92cf159ee8ad92beacf31c1c4a187baacef153c92b5675931612e435e91b0ace735347f75671890217cab37c85d10ae4922b36c2172ccd59ae0a49669809a4a6ab33c74313460e6cb0f56659eda3e742b6861f2cb95296a528998acc74e5c7b554a58f0e24cc31194a4ac9f1e1cb27566188de11c4148565f93121184a98565d8aa649f2a8ec47b2a39596e454871911355966a468f70ac133b443c2871f2c11595ea758298a56f2644a4a871b256d595630185f8aca7250493256518e32512c7b8564f9f6e591ab26d249253a4e22b25c54d0cfa4b7ab24d28f252a55241d09268ac8f24ccb22c6232b19590eb1f8f6ca7130cec19e8f6aa70f4e1c9c4833b1ed557864c595e124ad578eaf18996ac8312c4ae7563f9da63b3c30f94b6a03b2654409901cac7b02940538f6aa9ab53549a854a9813a04d4a54563ba0023fe488d9473176558e61ca94eb2b59585eb0b9205132558de4098992ac6b26543cd9021132620a4b19c813229158c64c3962fa43226fc876562d908623f49d1562b9a7258a6a938d4921c1589e077852b130d58964c3804f21b94f5e9eb898cac47141450785069e17180c78556218b321ad4b0d86a4ac3f1d5c3a6829929d62642b0ecf351026264c12f92aaac3718dc31a8f6cac331ea43d5914a9e4f3c9c7b856179a620c44699561596862d0407794fd130d584e4ca879b105249cab08c9950e9a20b4939560f927a4992b06d23514764b1aa1dcd2928763fbab05c74d24e558268b8870125a9581e67089fd19c54dc69b88faaac0b26543cd9272ac071d4c7d751298e8a44a2b00c04f249957fe4448368abfb261c416923cabf716b442d88ceabf3204c404528993124a244de927eabef4b7451392e4a2d745ac4c555f58b4223fc42d88d6abe7574c7b6875324e557c631084cb280157be5838fff165e2cb4a7e809f16324022af6c987045a4862af5c9952bd6574c7b687cb0c4250027e9c8fd1fa557ae4ca95d324e61d4c7b695e9895a1884ae755e7827204f47b555e591fe3e7446755e38ab623948a55029a052501aaf0ca352309577e7538f6eabbb263460192092843303461054f5931211bca7a54d3a67a30ec9a1901721c6400c9a38cc329aa33649a88cef26aa340c9ae8d15216634a4a698d3d21a235349948fef264a5494a10534f9b3e4d3a8d3d1a729c95596ab28994a93f24cca4f55dba93e264aaecc9971262499aaebcfb70ea64b52aead12f2116268aa2cd03128b142ae855898caba71e543cc8f6caba31d4c3ca92b2ab9f1e642659240ab9b05547198283005e56faae5c02f052152261c59488ab9302cc05b91ff206147de61391f718063032ae3d245139a4212ae2d3ab113d570e4149220a19343244c355c1814e4a6aadfcf6b22ba4a6aadec47f2b771634adcc4611fe956de4ca878f2b6b204c95955b38b1a463a840d081131d42be31190aea213369c6d49195221156c660b9513183156be4c48215250d56b614a89f3052555468279550a0ef1f9483b55ab871a454a8f3cf351026479c4c955a9833206744d15549aa9215744c455a7813602747b5556f86ca3dbc45c956eab4b0c544d1558b9266562a72ed1ff1cba3dbaad1cf3522915686a928d8eab3f1ab4359959d931204ecabf559b84b23dbaaccc9f3254d565e25a8f70ab2b492c4e5924cab2741d43e755919316042408589890d5a495a987c997261e4952ac7c8250f9d56364aa8928a8fb264c95289c32551562e4c9958b04be51f44cb558b93260c64952557b9da23b34abd898eab133cd49595577aaee) (q (ReplayFast.packedGroup 6 0x15c493e56db8c4652fa841c9950e9a420ab6cc8ff06da235a7e7c9950e9a3f3ab6bc3a1074a265c4728988adab14c429b90f2a65f3114b328c42a6a74d4c99796d317754cbe9978bd2ada72f145e389e517655b466d3956f1b515b3e4c5893124ad495692a8a5722955b362d29232a3d747ac44f56cb909a265ab64c9890d5a54c2b63c743108623fc47188daa967050ca5956c58c5a262ab61c191031a268ab60c4af24815afe3e78a4d0fa15af646c8a2f119d5aee4c589330d7a18bcb3b56b9a39a4e2495656b79a2a36c46948d9f1a7a59ccad056b597424c744c48bcf17a251cc5d99320a1f7263c87d9086ad67264c7ec92bcab6b26547d695b4ad63256492e56af926252c2a17d42f131d5ab690896ab9e423dc2857cf791daa4734a2d8999215e2632b54cf9d0be55a9e2409694ad4b241484f50b58fce42d2b51c9890bfe155c9355133890644cc4c356a18ae623fc44b569f807a3fd2b4ec78f13295a6e382949cad3340f47b887190fb15a3e768968ead2f3c4c27f56958dbe4722b49cdad237d5a464ca8797105249cab47d1d5231d5a361b39292aaab239447f909eaccf263c88589cf2489509e4729426a66f24e49675339a6724cdc60b8c19182230144f68c02a5e34e241fc92f0a99b1d544684f0d8a063c3428055eb835253ca88cc90b223140165968b071ffd54964cb90cf134a24e4968564dac9a2662b24d649132d587e3a1961ea2a345449634f999f3254929a8cf9926a1405680a90049f4b3e945e95353a65e2f52a92d52526a53feea928d90a007400ca1c8ffb19915a1e8018cc4aa4f400c66150e1a1c2549a7f7cd4f1fdd3ece2388fb2accb1b0c4c555f3abe626529ded3bd132145c68b89664a84b3b4476687552bc940a67699028a8b3391ca2c50c7a382431ab3cc81b2cf1582676a9608ac97592c4c556478f0e591aac5d16b2b1554ce1ca9532aba357444ca552baa5626529ced39d1311511610a821b288a49aaa8acedb2a2952ce04e94b2a9df53bc4ca5657842a086ca229268a8271d04a0953ed8b4a4fb2862c629096249029bfc28326fd40b681689969f7338cc7dc551d8e8e5472b1fced72c7d52a602494a8ab6711ecad953f58f324fd2ab7c3672add571eae3898eaa17542c4c954c38146530aaf6c621095212f492051ab862e46aa856c6270a9e164c93e53038f1a4c0a7eecf9f1fb93fae9ee8feaa63b4cb498e566d932a204c8a45683930e01ec90c562f9cf239bc80e93092c5e5a0c0f981f7243220a44ca5683ac5e5a0c80e82eb05ce0bb41888305061a39d473d8e6f1cf20b74b36898b215a57b486295ed2612265441487830842109c40992b32cae44440258995284a1e0c21084272d0e5a049c092f1044e411425c95eb11fe4c344a1889f10e21eeaaf5c9950ea61d543ab804b11fe4c3444b94331ed63ddcaf5917d1cfa47641d0839f299a235ab2bc99712861fe49848829104e20843c188ff261a595ca4488970f965a1490c809f09721eec43588d70b1e2624b338f83219e1b04aaa50c593321e1c499895124a542b64c88825132959b64c38829132952264ae895f131a08b493c5657913e1f2444e55eda612210c42b8a5b132e26644ca842708421e0c4149601222244cc98695ed0f065904409911f0eaa4acaaf6c98d045a57b40f488132566231c2fc938124ee181c0cd8988a7031d0c8b1961ea95b3ddc7b556418c425902b17d683203a0bac17382ed06220c141868e751cf639bc73c82dd2c5e2644a5689951052261cb43898b2702595cb1789911052261c984911100961e0c42e9681284a265c4cc9177208a23fc986889f112e1f2cb4294890972250c3c187f90eaa1d4c3dd886b11ae57d42d585a52bd649144c68211080a59b2a44c8132565595e924965728494e064c4858f270258bc4c88829130e4c24888804b2d0e5a04924965728494e064cb88e52702492442e88ff11ad459686791430d761412b42d1d3045a536ea6d898ca61b15d42b9917d045a26329c0c84d2849595e42b9248a84b24cc3c18951125256dc319862f29731d543a98f6cad031e0c42e9389133224ccb45c95124a544464c39111139e4932b00c98704665802b17c825132952b680e8e6f1cf226544148987295a078c0ee962ea95b470480e930905d60b9c1768311060a0c347378e791efa52b498491d313ce07c41138233046a26344ca88292222012cb45968110261e0c8e091cd1316431ca5c84b91ef226344a187bb0e0a3dc44ae9424a973458c4cb5681a94a262ab45c98d2d16012c409878323823e2c4d19681239a262ca5c967904f6595aa5cc98d132e4e244ae929506ba15cc85588ff0f962262b40d4a5131552b64ca878310524934a5681a922e552b64c691c10f0652b4b4084af2b9d5a068e096810eaa1d4ca5c9380ad03204c95954ada3821e0c899804b131a5a2c16e82eb05ce265c4ae94ad036247349c4898b1ef257c47ce96811ef21d5c3aa94331eda216c2b688ff112d5a06b4095bb278e3fd44c4846520d24e2ab40cf6d0ada41a4a1988ff223e225aa56c999295a1eb48bf95b72b9e5a02a5cd4b913155a063aa8fb6a2c70e741cc89a2ad1706cca52898aad07407498482eb05ce0bb41888305061a39d47378e7905ba3df4b41968b061a0bb4175901d2d060b9c188830505ba3df44ca8783104a) (ReplayFast.packedGroup 6 0x5f8608b92aca9d3204ca74542da52250b475dd2af1d764a42a6ed7bb26565372befcf8313454c3eaa492d114b24c3abeecc2317de3f0abedc8e50b322342ab9d6d711ca55cc4c457d9905a5f5e3a692b0a01b403480a57d58aea17cabe9c98900725f3abe8c9f9051d5f3e4c481092f9b0e7c91357cb91ca235abe4ceab1d223dbabe3c6d32f8b18749d857c388da3dc2be0c10525595efe1cf828eaf7b332cb038cccaf7737dc4af8df8af7333dc4ca879b19f14cce9af8be7266547de60991f6a74b0fe44cc916b274a297492857b78a0a284428457b58d0607644c657978ca6488c28090999de242629b1d25721324b8a9c8c10927213fa64c9878310264af29afcbdb23822f72a8cc98d180a3044a8c5577a46e13ac7fa57abaf562652bb5c9992ed64baaba5cd9b1a725d2a815c037059256b2781c03722a53c5e12f93891c960a42bd5cf4b2f563c5c7815767ab42367abccc7490e9e3db278bcf1711fe5232781cf032d8a5e644cc8f4b2ece23fca4685731e065b14bcc899923823b8476e902b071a0cccabb979911fe52342b98f4b09724d7aabbc9930e32561c9d588b92f455d9ebb397950e32561abcacee11dba4eac45c8997071a5e527f3d7a505214d7e8e0863f0c824d7c7f3502b9dc640acabb95490c9a3fa431f93630c853f9e77087190f063f9a781cf4b1e065eacbcb55cb8632572abc5c98b0c8a5e2a781c8ff119e5b147a588ff291a3c5c2d487191e065e0abd9c8e921c95ec62d29216af5f265c4549266af370c64bcd57ad932e097c7fb518b8286462abd5c7191e055ea640987baaf4f4c6caebd011237944867a587192b0e1f644109120ab573dbc01a95aaaf33262c3cb96c50c665e64b7387132bad5e8e4cb825f2f455e96238803d13115e4e4c7822d2c7a4ffabccced10c661e5c7a596c51dc23b7492997990e32561c9d588b9132e0ccc1c69793293e5e8e1fc9294af43205c3a292b0af3f00f4280579d84be0a62bcdc035053556f63a795bcaf335794bcbc8ff29723c5ca465577932e22a4abb4f3b9e763d24ac3579587f2097c1999294af27264c25c9766a05740ac4cb5791960e487c4c495432c2a58eabc7cc1703aa3062bc6c1d92f172fb460c8bf728415e26116813f042a027c215820e9e973cf47a59586a9db08b404f94eca82f20bca0b57878e9a5dd2bc2c7d314a61f42bc1cf6d2ba64b527f3d1131fce1f4abc0c991075e09f4930577f960e03340648b2f16824002bbed4b9119d5dee5838987165a53f48005009960e4022bbccbf9181a5c7ab62cf391e8a561a8e0d1c12d8a263abbbc48110621dc2bbac82d0ee15dcea938cd8aee3264c40d84b9230d5dbe1fc833321ae27a4974576d8f36435a781cf031e021f4abb5ca0322ed5da631386291ed95d9e4c99187149e4b02804d0091ffe53f459757658d6a48d2bb1c98f238259f2bb0c75327455d7eb3286932ccd5d762d6927c9ca32274521889ea473261c23b91c7206a3db42649238a7cb263436f93e4a93f4f7412f949e9cb7395c72d82949cab39547288294aeb703840779622aeb3141c2829623007a599491353c788fe4f1ababc25f27160a7c1475755931e1abc9155753931e18ac9155751aa924b7aba7cce12306338aba6d015184230daba5d6291b155d264c7822d042a415c838898b2382418aba2c8132e895aae2b988a2a93f527c4c9520fa41e5aaaba3c109255d39d696b8e7525495d1625c87baae87264c25c9742a1c34cbc8708ff12872535c9918d4aa02b4cbc80a51bda65e46f280bd32f202d4cee997933a9f834cbc7e05743932624cc8a757418b4a1b5c2fb573f8632264ab9ec8fd11b148366cb8ffb1b3e48349ad8d8b2832361c89e8db0ad77262c25c96baae771d344ca5739931e08ac8425737a08a3f4aa3dd2a5254e0964a3d573587e60fdcb61573387ee3e2aa7dc98f085653eaa69d32f17fa4ce46088fc128c6534aac6c7972b1939967318e6523694ef64c8905108f24ef28d3ccdb234d418e4cc878f20c55cc64c3804f28815cbe4cc879724b55cb635786a4ae572144b2e5463984a47dc9049462ae530e84434885d255d5c9e79a831925661e3c4c9565588f25952b92d51313155afe4ae84cb2d7d53ee4c794fb139a50d2a30c98d28c2287c9735723978a186c5e3572199c21e04671571f98462fb47e14f279de63c9c9355403a8061b7c4c3571d8e9e5c6e23f92caae33225c52b8898ae2f5c24b7f56d19b4e36a445d96d0ae2b24bcaa95713a55e5526aa4898aae23262c258863324ad5c3e23c86030bed5c360ed9274ae173cd440793d8ab2f565c4c957098c02181482357079f023dc2b82cf0b0ab63e3ab81c62b2a5d3a164c6822d24f23a148da5701816602dc14856ffa07a5a642629054adfb027c4c356fb932e3fdc1c68e8d9d1a4a52b7cc4c92479565eacb903eadef11ecb4a569b93261f7cb4d56f5a7561c6445056f3930e263403d822d21f239dc93c56f1aa921ae43008fb2addf263c0a690f6addb01ecb1856eb9c7a38dcb1a56e9adce24a2b71c9950eaa5a42931c99124c626fc7ca4e9f9d3e0f64169899307a20f844c5902f132a1e6c7bc898b1326265440984b9257a2654adb901d0eaa1f143e196e728025b8ab73c62f0c663db2b72c5550cfa17fc94f56e39f6e24a2b70c31f2b495b7e2b8927cadbb))) (q (ReplayFast.packedGroup 6 0x51e66668991196e482ca3c572b8b4215b4b95583190261402c17c7212e2560b626596c0a63f4c7cc1651f3a07a12d48ab545f88fe3fd29fbc4b927ed46b6bda8f6eae2b1e1cb8a52e7a5ce46b4a46945f23e560b688d94c72c755386666899119823354a70582b906a4972c11cd8b304553a63c194e8b05336c46cd969329b95f0608b97c0af5f265c38297aeb04f5fd4813d69b2b2d3cfe79f9026b04b18343088f70b047366cb495821a2ce545423b923f943a48fac0fd4b910522022c0dcc17184147ae7758ef70bed60567be8f70a537232492752f7a5ee5e94bf4d7b72fd21412b74c6c10d762692787d0251e1e3dc2761c9951d8656dc3aa8753119226543c78951131624ccb7457bbaf76263ab8dc98f0422088c92257e5a242411481753c78e8616a49e353bd9dd613fa762c8b3116e2692c03d8071ed93b0e7618ec4a09b41349de4ec3932a1d0c3c19564a04f26448138a1525715eee108822524893b164cc8ec52f763b0c4ca97e5131e06a44c688ff2e365f944c783c522da06c41b6837b06fa4a6c8e690211ef206a44c6857312ba2654409898b06ee0db4b2098151f3a47acc0d92af2a923e8ca5c92b2b03b0a9c154901b1efa552c8e99650b037250c43895daaa271c04aed4ec3af762664bf28ec31d893fc645c8f70a17b1df47b8557d932a1e0c41292989d8726544c781a9131a23fcb8d81a9131a25744ca878306ee0db41bd837d25364734a1998152d415c6e4c888250e422644b5f895d2d422324b8d911ea53700c494d82a905295eee4ca88132f763b0c4c84ead8cfe19f4a1f877b1ee1606645988a0af77265440997e5131e3b144cc898b097206a44c697bb06ee0db447f8573303245b41e291491d5a0b4c4ae8821104e605472896a10f821f2c7f4915725ca2504abe92949d5b3b14bf2898f132a26640d8963d2cda261aabec8b3287d60660d4898d06ee0dec2b9899530324afc15182b7056a0ac43c1895d302a55f2c0cc995036258f4b368986b02b2324a77509988fe5a7a761c9950f0620948a454d7815a4f62762c9952f765f944c7837706da0df41bc88131d8a535c10896672cda261a762c9991d8a3b0cae392452ed64bb44c5966522da45ac1fc84b90a0a1404c0090252132495aa6bd7e5131e0ddc1b6837b06f2535caa4898b09726054bf2837d06f2599cb368986a9af204cbf2898f06ee0db41bd837929ae6064b328217042a262c25c85012f4a5422c0cc3792fca0df4b33966d130d605e99490d0af775f941bb836d06f60df41bc91c12f76262c25c9817132a262c8e097e5131e0df41bc98190422599c92289870446263430f862129724c8ac0cc8132f76262c25c810d021255248e089992fca263c1bb836d06f60de4c0c966502ce085c10a81e10a0a140414882951de2600c7568eb306460c9485e8ff113460eb47618fe32ed640bc8b695e1230a4094a899274b0335f941be91c106f2599cb368986b02f55244c793ff22163b147499815acca059c10b8ff12a130a4414a8ead2a114c8e40987832f213fc64c5899907e23eac976898d1d6e57844a19294af770db41bb898b285a5eec4ca54d793320fc41ac8eb725d950e61d594ea9f5726641f8840325d9534e1f883f5134550b68b58943255d5eee3c183792fca262c4cc837d2f761e0c409837906da0ddcbf2898b097247044c7837b06fa23fc7e792b32292264446488290756261cb33975f013e085c10885010a0a3bc4bd28291052a600c75690252b2e5fd4a1657bbacda261ca17898d0c3e1884a5c94eeaf2320a494c566d8f0620a4b3657e5932a5f943c7898b0c5624ccadb88c912a224a29afd35f2f215ee6bdc97bb29a54836bdd920cac774d7c583963aa1c35ee49af8b0721c14cbebdc8b0726be4cbc7d5943929ae3fc49918d46a9bf5eeca6f54e3af765ee4a7154f1a6be2c1ca785419af765062989d7b926254c5e583935f262d4d16bdc9344a1c75ee48714fa1960e3e82809cb0726be404a98acb0726be4c528dcd7b926be2c1c99791b8a63f2c1c98f5319960e4d7c98c5529960e4d7ca944ff9960e4d7c7fc5001960e40027ffcb071ffd446e9af911aa6234d7c5839310a66b4d7c99a5331a6be4cc45f48c00a1675eec85950d1af764342c09d7b91a0160469af8be6b01f4d7c5f2580daf72340abcfd7a50b7e489ac05d80b2f3e0a62c05c81b08e614029fbc81b27ed53a63a694e8b01312e435797eb1de21402bf5c6af24465fac97b57e5afca1e0c4ca5807a23e15c444b5805932220c4bcbc47d259560067cd92e2afcb5f944cc837706da0dec1bc88ff132a5fc44098755119223344618743229260044148827130e262c35784b92ed2594c352922b2fe61b1cbc492230a023bc4bd2829130065e5c79092e3205e5fdc788904522423dc2c01c2df21ad3d0677c903d1ee23d049615801931a262c30e86af0b4a1b4435257ff91fe15cc4218e50a5d3266497489e924913c86790903eaf2f262c25c86af12863e6cb4d979724ad5ff615490e6aff740949b1579fa9265e7abfcc40527cd5fde2b48f291ca15fd62b488ab1ca15fce8e081a924555f96bf297f0a82319f4a0857f1932a204c95957ef80624daabf6c07b24995faebd297e9a9260a42bf3c10925595f9676a8ed729722652b89c95d2d414b8e97192f322d65c4abf1c8312929) (q (ReplayFast.packedGroup 6 0x620667598131a215386a709812a197432c494587fa7562272c3ecbc5178e550c7be9824afbb2fe4bee56cd8da25b32c39d5a11bca61cabeecc032bba3034bee587b986e4052c3cd11b17f23032b4ad1332d2a261ac3bc03705920a52c3ad67326aa5684c39cd9f29bb36c499294dcb0e35b5c46b586f81f2268aa68c84329a161b680a986ba8f2604ac34c299137a0a5a98cd31923795966a359658b0cf4d54ad0941fa83e5062c32c36506ce3dbac31cda7115a36a2c30c21f250d59762b8965ca6ff012404e937eaab7215c2cc955ab0bf06b49c8585d8ad622ec44c585b8aaa4bcac2cc9332db5615e017936ab0ab61349b65853a3824ec44c558518ade42b2c27c94112762692862c4c9218947be36b91ef146e48d2abcc85712a255e2c26d31b26253ce604f9611130d3d167a28f39113959464ae96512d41612e30f86211ed9612676c903d098643aac23c70511096116aca8986ad1326644999688b00b1d0c46d515fa2be60128d7c98b128646bac21cc172f6a3062c20c56f20b53a4e8428e93221560fe85c8f8eb04f1c64c13583dafca598297bc6d924b94bfe4c785990c564b1ab3cd67910262652b3ac57522f951be4c490b928dd586e4ca94b92b6d420e858950ca8ff1c4ca3f555b8e7a556ab3cd6791312420c35e898aa107420c8e0961b0f0e59e44c4837706da262cb3a922912664abc1e3895124a147ae2b6927cafd726242c788e52d45420eb0d87872106262c499885712a2494a841d61b0f0e59e44c4837706da0dec1be837911fe420c2c7898b09721af449997eb10ae25448f592ff132e0fe495795492452467c83591852f563dc47be8f111d520c6497b4f1b9f9a3dc423b8f1ab077269436386a4a107586c1d790831321609e45c8898a3d726242c792bd207e1f743f08469306e140428588df11ce14dc8f589a523a61b64ae357eb9312163c4c58fcb0aaa2304bfb9184a5ff26242c7898b097223942ad96a32a0e210ca988f8f230a495c81e97ab2cc211c478592ff1e225fa2b0dd61b1329535e4c793bbaed25d52bafc9890bfe155496c582d8c6e60b2bffc94d134957b62b488bb1ca1586eb3c89892c361af44c5561b8f0659e4b0d95ed2382262c25c836d06ee6004340867b131223fcaf8963f297226242c788131012209c41094292ca6427cb84911f08c245ba971c6d10d4948464c78599258d57b6b3c89892bda0df435a83792cca599cb368986abdb1e0caf6881325653cf679e898aabdb586cb3c898906ee0db447f88c9119a230c3aa98370ae657b43a987552422586aaf6c98b097258fc7e594b91f5a1884af692e32d823dc4332948ca4231e0c4c595f122e14d8e42193a29e7b250c790c55b2bc1586e3c1961b10264acab0dc37906ee26344cc961b131e06a47908783102659e44c4836d06f62334461874d0e8626444c584b90d7a60dc79e88c3119a3f2c81f837906ee0db4466916b205e50b494a96fb208a4d8a79ec99913124764bf295492cc2424a9b1d54926c560de4c4860308d245ba790c7831e42204c9594f21acf22624472837906ee26343c1881306da0dec466898b0972250c35e855b2a623f2ca8391852cc23c3cbf2c2df05de4ba2bb0cf772971586e4c687832c3659e44c486b50b3223fc4c584b91286156cb2f92572ed2213cbb0561b932e586cbf85803a38206a4963561b931659e44c486b50b32204c4cc837706da0dec1be83791192230c3a687550e861d4cb2989912ed24fcc1d593b1258e1b1c36c86d703523f2c4c38fab2c361ad44c584b93002204c4cc980927de488cb308f1130063dc4bf28f20ac374b1c8f4809f058a513c8a8536393120db41bd88c9118649a493584710bfe0a5481e82cb20363df47b896c50e324b3645c92cc9d8752e43e596c0acf32654b3c878f1d86265cadb87530eaa262cb73892f2aa559e64ca87832cf15ff68b8898aacf33b0c4cb96791316210c4ca881312ba57c4b50871f22e21d549595679932a1e0cb3c8fd5132159e6761899706fa0de41bd836d1086262c4a184b9131a59e44cc8995102659b44c3942f0d5e5fc42d296c7203e574446187552ffa5ebcbb4922330124d8abfed1e927b202ecbfe5679932a1e0cb3c56ad931612e497b85011de25ab2b3cd679132a204c761899706da0dec47f85731086586c4c798371e7a027c4c592110d761b04bff91489e7b2654b368986a423262c4a184b91026484497b85011de2483c9d58705113a3cf4ba25837acf22654409898b0c3e1884a5c92b2ac373b0c4cb9679132a204cbf886d10b4a1d543a991492c361a9435b86ab2fff5ffc4108827219d59e64ca8783132a204cb3c9837131a26644ca88131d86265c1bb836d06f60df41bc88ff0756210cbaf93bb2ebe3b0c4cb837b06da210c4ca88132fe2230c3a194d7131612e44a186af2fd66024bd79362a777263c0d4809f2cce5c6cb328217131612e44a192f7300214047888ef12776609cc1c567993221d34abe575faebe2654bf887550ea65da44c5575fa3823b0c4cb837d06f20ddc1bd836d10860eacc1b898d1332265440988ff131e599cb8d975f2f12085c4c584b912864bdc2808ef1304e60e4b3c8f13277560e601e9508b04f26344cc840325d64bb44ff9826a63f2ecc98f5837932a59b44c35835905a4a62c19cef10a093e5e25c89431f2d) (ReplayFast.packedGroup 6 0x537c6cf8d8b26b658a49ae8d39216634948038d13203262dc86891bd26524c946d88da72bda0d9445c91a930fa63865f69528ad5b624c409898d2be252e47ce861f25ca49f432a86512d5964b665b8c2f1742402c9a9933330222c6480496b5301e2ff499c8fc1267a2ecc9908de51332263c6cb9205131236e405380a5132a3514c858813165e4524c52882517f2264466691f7241630ec9a190172a4e3364677980d268a4d1cc9685750ade15cc4c68c052ef230dc80a94793026345c6948d3d2ce63e64c7081fb32664acc4af88930f8652e46d484af26aa4d7485990072032434499493251b62367cad08d851b0e638c8ab82d325e164ce9028d171a5234f44c78d452ce63e644ca881303f64acca5c84af3262262ac70c98b240a35146dc8de5241a58a469c8d251a22341c4ca8999185e263c6cb992b1b524d54a0c8db11b3e56846c2968107f24ba481082d302726382c96d205196e30bc5d0900b26a64cccc088b1920125ad4c078bfd26723f0499e898f132a204c8a48825199a2644905934317664c84c858b2f314a2fe48fb8c3b202e549c66c8cef301a4d149a38d45014a029c4c48e51325a257c4ae87c3180a5de461b901528f2604c9028d171a5234f4b398f991bca26644c78db913164d3c4cb8d87073e5a04ad094df1b1658a469c8d251a22341c978992f23b164b65d08b1920125ad4c078bb32642642c59798a5325a225ac95c4b91a8a26544099149104a209c41092b3312664aac98c98f132a204c9599893229220944c888271042351405280a71bca26646178d971b7264ac6d488a126aa1f049ae90b3200e40648689329264a36c46cf95a11b0a361cb4098e322ae0b4ca19592b9322204c6f28999240a36e45f68fc3325645968b288e10d82594ac97c109204164b64c78995102645243e08e51240a32dc6178ba120164d4c999981117fa4ce47e0933d104a33344c8920b26862fe48fb8c3b202e549c66c8cef301a4d149a38d45014a029c6f28999131236e495998931316649c6029779186e4054a3c98131a2e34a469e96731f322fb47e1934f3257265c6c3839f2d025684c3b94df1b1658a469c8d251a22344c68398b72f4646f41b383652022610c7b7534f8972365c89e894326aa5ea49ae887121663614803934eb24f265440992b3312650948a487c10e3e20944c880a5014e649ac94d4110cf1649eaf891712972265c7bb95f52d0258f47a2902128656496c858986b24757c44c5592188f617cac8fc74310522022c8ec99510524522c0fc813303d5f8e4c8874d2fc55b66b6b839f2db2646e4218996ac131d4cb0459199e6a626414898932fc5645e4a69516a74326244cb839f132a00e4c5d98930eaa52e4148911f2bea0c647a2ce511eaa26244cb839f102612e47f492c312823d149d088f0b22b257438f88592d41644e4ca94b92531644626490c8afc7264439097e2b21f26344ae84cd0dbe64362b994dab21759b44ca527fa4fe26dc9405909ad6a603ac83cced302564168e99258b207262410a81392fa5640665f98b0a5c7169497158ffb1d23082a2bd0052012515c58c5495932220b4a4a586d986e61b468858fda2363e04bc69542b1f72d0c07a8b40b1f31d543a99170b1ef58444c858f3b1e6265ac7aced32b6963ce94a89d5251d5fbe05397eea29f45ac1fc914eb1e32d04c37c0f730dd63be8b583f92ff563b6b608f6ca5cf26342d286d10ae64b9ac75c98f03525e4c08d98e2b1d3482460258e791c6210c46b58e588fe447ac5fd8bf237946866d38da921e60d9c1b291a0b1c70294053963d31c30424b5c58df81e63dbaad2d08b225e56927a4c7171e922282c6ec575113d636e01b97beb1b3305c60c91ad83aa46b2c6bc8a90e2e2282c6ac13130bd4ee69dc9188b1a708e492558d180620a527d8cfb12c5162ce6028c212e3e62ccad85451980a2e844c48c212e3e51448d4963ab19f0d9494a58cda37a4044c65cc17183256c40ec81d523f55376b148ffb1b3e537c9ad8d8b1b0e44f4a6e58c9982e30640ec81d52035631e3a698a6b0c30634c3058c59ff6367ac61d7a50a016306108820eb17f622480858bd931e04ccb3396650a0162ee4ca88132565597630f965ca6bf4a445019292b14b2c645d098a522363e049af58b99b625062c5bccb713223334905984cb16b62d44c850bdac2a58eab90cce119c65c8485e58b59f3a1c74a8058b3a8ca446a7a2cf451fd5483e9079833b0661402ab7c8bb2add5d264c7809f2e91551e8029009282a2c628e8c98f22ba4742b03d8132c0e551ac58ccd531393cfe4ca880f0e864acabe6c98900725f327a4cf491e7d62be1139070b15b30ec80b58ab8c3a1abc96458a9979e603ac4cd8990521629e4698a59119d5b2eb6b839f2d96235ac52cb191742262488d963b28aa46a2a9dc2c32a75628e1169056b14352e4a77589fa3fa2f1aa67c4b1299d62766759812b13700e4ad75899853a0a3a7e4cfc927555626ac48290b12f0aac15791e8b12b4c8488d534fa03256849a790d0b1271d5c4ca55a5a9d65692c48c99526120a9c8a48f3530d15696ad29868a99f1884a67529785864a5ac47d8651b5162362b588ab0ab219f494f588ba2362fe2b94d72911a5622688d8fc2b10f3ccc4675313a2f2485690a90d0af4f5e9c989588599823352c41d4a10a0d))))) (q (q (q (ReplayFast.packedGroup 6 0x619e6cb89971b0a44f4c33541fa6aa507ac8cd38925d15afe45b9046b25f26641fc92e9325e4abac99c7e32585644e4ca8989322600e44c782153266210c4cb839f13322ecc6178d452d7e64644cc898f185e2eccc9999131a8a5afc5f688431b0e265c6f28d1d1d8210849a78d45131200e465b8ba120164d4c999981117f64ce47e0933d073e365c9028db92416625cc4c8ccd1fb20c6418a9343323a341c8718b2f268e3ffca6a96b52642603c5fb91f71876405ca938cd919de603468a8d291a7a59ccad094df1b3e362c9ad962926ba34e48598d25200e344480c981321a251e49949015264a30dc6d88da71b5246541b288b92baa61f4bdc534fa69e2642c8cd5eb130e6464c8e57b99842538e88d91f8ad7f26245d0900b26a64cccc088bed1086262c6f28d1d240a23fc6dc898d1806643c9048b2f1ffe5ad4990980f17ee577461b90152d7e361c65b8bfb26723f0499e8c11184a30ec80b9527197e336c99f91a7301a4d149a394d50ae6257401c8997073e365c90598973132333418c8d0729c65ee48de8da71b524044c13836532555afe4c88721104a5c74b5f911eb2573f0cc3e911ab22732dc6178ba120164d4cc088989133264cc5f68bfb16324024b5a980f17ee47dc61d90172a4e2ecc990881326664ce47e0933d1086265c1cf898b1b0e216c6f28d1d131e365c9028db91a8a642c4c38b2f314a3ac4c899937014e02948a48825132233349058cd9268633bcc069345268e5354c9595f1314164ae6029779186e4054a3c98131a2e34a469e96732b4264acc5c520d904a5c72c5ccd9f1b524d6cc5c59139a8a32dc6dc898d1806577490495f11f8630dc8089913202a46f44128cbf28f262dc8d38cdb3026344cc06933f1a2e34ac6929345269234f469c8fef2c5253549064eb19a8a210c6c3885b10ba37944cc8c2f131e48146dc8ec108424d3c4c88ccd241633649a18cef301a4d149a394d531423b34ada95f1131a3014bbc8fc3186e4054a3c98131a2e34a469e96732b42537c6c596291a7234946888d131a0e62dcbd191bd1d624044897908b2baa6496189961eb143216cc505933932a26644c799330ae626340d485751312649401c821511fe64e404f95eb045a3b0421090570b565b6446798930e9a0a5414889911d660a9c1548fd9323a552c7e2901b2a6e100c0e99274adf35be47ce5933932a262c47f8989324a00e44c7993312ba2634c9c809f2e9216ac46796d931261d3414a829113220a9c154993ab267263c47f8989324a00e47e989913266027c9d097490b56233cb6c989331320a5415382a932754e864c799253266027c4c688ff112e1c7c7e98991284a262401c95f1326a3e749d095e52db21f1cc4991e93132536c15382a9017643a2c9cd90b130d612676f9848b277642c05d90e69f63341c7d85933b216261ac92ccb71bca34745d98c2f1b2e48145d0900b26a66044999898911fe36e458c90092d6a4c84c078bfd26723f0499e99250ad215cc6029519187626546a2990b269e405c4098b2f13223334a9398a524163364bbc934319de30dcc069015268a51e49a398131a2e34a469e96731f324524c9987c3112636a49aa935d2166401c80c90d126524c946d88d9f2b423fec6c28d872c5234e46928d13316e46f4c9d8bb3185e2e8438288752352235c2e79938b27764ec4c559339a8a642c59789951bca262c413920528f2604c68b8d291a7a59cc7cc8573180a15a458c8c2f1b2e36e425c99331b5222849aa87190f824d748d490b3200e40648689329264a36c46cf95a11ff636146c39629128634e4bd48d2510ea344c46b98b70b9e64e48de5925932a23fc68e9925325a26644c497dd11fe394468e8cb7185e2e8480593532666604458c90092d6a603c5fe93391f824cf45d993211bca48144c4966d1a8a2cbcc528bf923ee30ec80b95271f7a25744ab8c052ef230dc80a8cbf234e336cc06933f268a4d1c9a7993313153ef64c584b91a3a481465b8c2f1742402c9a9933330222c6480496b5301e2ff499c8fc1267a3f4c666899124164d0c5d993211332263cb368b2f314a2fe48fb8c3b202e549c66c8cef301a4d149a388ff112e1c7c391948d1a8a108476088131ca26494c968de51b2e26246dc92b3203a407cc498821104e1f2c8b29685132e361c7de839f29aa5ab4c9e88ff291a225c38f87cb1312204c4108e510972209c8b28997073e5ab43e098931fa62644c9495f10d96199ca5c8f9d24fa57d4aa48f231eaa3d141fc929306ce22dcc0e9047052a1b04c055929abe252e47ce861f289664a2c9ecc052ef230dc80a94793026345c6948d3d2ce656846cf935b26ba42cc803901921a24ca49928db11b4e0d9c1b28f6f2d0603b40759108afbb64dc4c6895d131632dc6178ba120164d4c999981116324024b5a980f17fa4ce47e0933d1fa633344c8920b268626244cc9937131a300c60894631876405ca938cd919de60349a28bb32642379468e92051b72643c9048b2f314a5f7461b901528f2604c68b93491a5234f45f68fc3202246f4c5b8d131a4a34e47f78f99241a3514b14593b92865d12c9ccbc717da54a2c9bc98f045a06a49ff5935abe245c29a7c8250e9a49cac99cb191b2e48146dc94793026345c6948d3d2ce63e64c9984b9102636e49a787dd22c964ce4cb8d872b42) (q (ReplayFast.packedGroup 6 0x5782b50c8252839457e4c8872122bd644e8c687daa51323fc46796d931260a42af0d5e113124a2401c898f32265a841158d45132a04cc61781a9282a571c4c38ec1084220a4c7b8fcf22923e4c1d48f3531265694c4c839f1316265c3aa875326663794b739714a667265c9058ccd196e2e8480593532666604480296b5301e2ff499c8fc1267a4d0c89e8d851b2e48146dc8bed17ee47dc61d90172a4e3364677980d268a51e44cb964131f151e66028c0d184230dc80a94793026345c9a494d526aa4d7485990072032434499493251b62367cad096731a7a347469455e19332254442b92531266262a944d2892bc2262c42b8951126624a4319862f2c355786b5099132bc226244c584b9131e04cc42e8843132e617c1cf81a93216261c4ca88130456582cc5089911eea27041d997ef203e41a47b598772f7662f44c489911086265c1cf9877138232dc6178ba120164d4cc088b1920125ad4c078bfd17da2fdc8fb8c3b202e549c4c5933326723f0499e990b165e26544c7813303d234749ce8eb1217a591ac5ed1372a965994b2385010316043401e9280af7712e4409898f0266599cbdd98bd042e00f4a8455e1abc2262a944c99912a2215c92989331315578625c8de52d42263c0d48cb7185e2e8480593532666604458c90092d6a603c5fe93391f824cf4c858b2f130e265440999131a8a262409992051b72582c4c88ccd07660ea490597ef2686578465b8c2f1742402c9a9933330222c6480496b5301e2ff499c8fc1267a582c666899124164d0cc8983a9076627046f2990b165e261c4c796a1045635144c48d97240a23fc6dc8421251244dcb3282111a3a2fb45fb91f71876405ca938cd919de60349a29347324e301460695d5186e4054a3c98131a2e34a469e96731f324d6cb0589912d42644cc8592891a3a481465b8c2f1742402c9a9933330222c6480496b5301e2ff499c8fc1267a333490593431312263c0998bed17ee47dc61d90172a4e3364677980d268a4d1c4c38b2f07660ea421088ff1bca44dcb328211324e301460695d5186e4054a3c98131a2e34a469e8d452ce63e64bf784b9132a204c6cb8db9227a4d549ae90b3200e40648689329264a36c46cf95a11ff63614b148d391a4a3444683914926125cc403e968130be41a41cf898702665fbc1d9901f0a025cc401e983900fa626420182df25e14d6e4cb8d872b42367c9ad935d2166401c80c90d126524c946d88da71b5244241b28367064e5894aa598deabc343dcb3397bb317a0294b32821717da00f49598bf7312647dc61d90172a4e3364677980d268a54244cb8d852bc2301460695d5186e347480a934728f25354c0998671a2e50eaa84c39f2d023eaca8455d5a0125ad4c078ba113125de4610963b2baa2d0c07c8b40b24f582c4c8990b1a3a261c09997ef09722cbc58c8d45132a4814af895e1132e361ca6a9927073e48244ae8bed1a8a26546cb8db90ea61d54a5c98070ae2187cb2587191ca246a4b1d91f9184230dc80a94793026345c6948d3d2ce656846cf94df26b6362c9ae9629216634e48038d25203234448688d0726524c946d88da722120d8cc925927a4e64c24b98807d2d02617c7b58f792bc94a264c784211312642c4c399130266582c4c897ef13825a840d48995102623fc05281e92566407cae8989325121d544c3895d2be2601ca5c8571324d4a269448997073e5a049c8939d30ee3daca28964700f6580473b9488a8a3301458c90092d6a603c4c4898f3216261cc8981332c1626449448bed17ee30346c38997196e30bc5d0900b26a64cccc088bfd26723f0499e8ccd24164d0ca8c8c3b202e549c66c8cef301a4d144ca901d104e0ea41d984b92d4206a459788130456351490288ff02fe060c9e78d1d2f4a4d1c280850729aa1b0435d912128a230dc80a94793026345c6948d3d2ce664c4c52963b2efe2d049f391b4ac8f264480d8f6f04ca41e29f3c0f701f24f9a944d60b1322482c6668cb7185e2c6480496b5301e2e84805935330222ff4a8c8c3b202e549c66c8cef301a30144ca88132566624cc858987131e40744138821014a2624c8981332fde12e46f296a103522cbc6a288ff1286459472885751a3a4a24b40939131c6591c450895f0f86455c81092f0a51332dc5d0900b26a64cccc0890092d6a603c5fe93391f824cf4666899124164d0c9a29205268e44f46cb898911fe36e46c294d526aa4d7485990072032434499493251b62367cad096731a7a34a468b981328f2405461b97792c7605fcbfa928923521c1498756478f8250cc8109156ad432634b5088572c8e262ab05c995104a582aaf0c9952be212e44a195e10aa652e4a7756a1933226344ca8989131e644c09988ff02fe5a8410a8039282a4f3c9438987132e5b5c41486df099a210c46b85e324795a864c689952d42648cc5056a1931a263c4cc89951312642c4c399130266204cc8a857302fe23fca1296a1226e59944c59935097257c44cb8f9d2bca52e41cf861f24fa553cbd28500aca30b4c92456a192ba5a844c789993216261c2b99927131551aea359650a2d30cec4cb530b8ade4c2a91fc98722ce48fc8b459139316644c42b8951126624a4319862f2c3562e63ba84790ee140467ce905709965a12bdcc843132e0fe4810966eb2273cfcc89534face6) (ReplayFast.packedGroup 6 0x3ffcb46d90b165d459630e972ca523257439097189d1f1c8cb8c593b808a4a12c43cd2b1a795b3630e96ccae3f01ecc2258fd932a20a48a45277832a49dac59cc05131a62ccc7e971eab2b1d543a994d6ab2f3b7c76c9596b147628c4c6589fb13e2f12ba5d74b1b595b0660b8c1923021a1c8235283abce415a9a2c9552961400e5e29825178d5ae6b1e966d130d51ee4c9831928f538e671e8e392d7163d676698f4ab9b38dc71a95cca6774cec8014fc19f82400a99ed33b2679401e7e0933ca16742cc803500fa166403ac06d80d26893b0ec068d16b023603468a4fa59f4a60429a9d3533021405e61e9016b01f2f44c07592fb25e265ac75d8eb285d3d067a08992ac9363ccb2458f7b1ee26627a4cf4913214bc69788998a15f3b4485754bda97252f28f7d1ef131d62aec55898e9e6762ac4c75395a3de263aaadc8fd2ab53f76bc88994af1306a4bc4579f874a5e7abb7d76f1331559e4128991261220a4ab3911cae3b5c744c855ebabd6263ab47cecd2d1d40a67669028a8b33914a2c56d98d825b62a67c791299d635619e98d4acbb2124b2e572b8c3e5caa991d3231329615e04e9856acdb59b44ca53f7a7ee264aa0bc6e9282d5e86bd089949f6755247d94fe1aa923f8272fce691cbe3f72be4ce7b2f915fbe09e97eea37b00cc071818f00864a12c70d8e12379439e79f90e6b14362846d35899a71263da9afd35f132d62866d48887117642329ddc98d0c6e132c36890aaab0b261c0719584a8d72574a35556faade3942762cec51b515d7602280f51f893c8e2b28e511e465d727c2d1431f0a433aaf0c265257d439e7e790e6a2ff599410a92c6a1cf5fc48738991138226248bf898b1086265c1cf885910b65784c4988c727762634c50803923d262644ca82a71fb21d54a5c991d2ed240a44c393951e6562864c4917f2bc2231c42c885b10ae26644c586af10862174c508ec30c524b1a9ddc98b10b62654b2094b8a80f132ca0358919ca222844af918c9fab04d40988f6aaa5354a48de5737a4f245f42ba9736a1030d841af8f6ea50f1adc35590ceb11f623c6d35289916636a2c3ad4d51a7a61d2b6cc81d2ca5589e4c396272fd94cce3e59332a2ff578447f85a522fe26543a688cea2ff262c4c890e722fe05fc0c28187030257844c480390b4a23fcb6c88cf251256bc943954d3126420405b80ab052a0a9c7e2517fafe245fc7ea8990a2ff439caf0917f1312265cc49817f030a061c0c0899532161d4c3aa881331224eec4c5590d931a2574368990ca5031b4430e86a49cdb46d47369274a77726241cf93bb2b0200f49409287052a04340f592e6a5ef255c97b517f91fe439caf085a5132a1d4c3aa88d7102623848a488271316488c357976922861a942f38e50a1cf439c4c495e10b4a5b648bf803931323f648a4899525664c2441487553126261c14a82a92506447c4c5862925f2590483a898d2d825652941d17f131257842d296d9007262647ec92b3250623fcaf0917f131200e4c4c8995310e3f648a4882931260a5415489872612027cc9d5283931626547ec92b32ba21d549dd50e79f9e2642b60d1d3045a48ca799d0752b29621e4c6895d310d45feaf085a511fe45fc79996c12bc2262c357922b0c5262828bfc99912a2215c8bf88cf0c7618f4a5c8994b017602c14a58a1b142265272dcc21201944fe6d38da9116e36a487996d5116644fac7fd8ff2ef139568d08e551cb6439a999c7cd11413d1668e8d24a4fb41d482a56c19e6657844ca97f1284a1d4c9dd898a9e6757844c48f3310ba210c42d88591d855ade6109343187a438c80b93472a4e5354a0cccd926aa33bca0c980d2d6d3b0e4c586af0972265c1cf89952fe23f54c8588130eaa52e4c4989913122488cac098092ed24be401e98ef20ea0a5495782a9021a4444b13901aae2b3dfc81e5821930e3b74c1050158df64b0a98bd31720293cce79981a92bc216944c488ff132a5fc446b87530eaa4074b8a895f12a21f0c3e68ec3027204f40ff96c12ed2262ab60d6c11eda15bc728927d10da265cbb590211e8a262a761d5e1132a5fc43a987551d865da44c54ec39312642c4c395e11faa2644bf78995203a5c543e687c312a2257c47f97f10ea61d542d296d911ae204c79981a92d823db47bb856f1ca249f4aa4886d132e3b0c0f6898b2ed640847a24ec393125e7cac0898aae2b57847ea899132163ccc47f89952fe21d4c3aa901d130e08b44c485a511ae5c5409e81e703fa3b0cbb4898a9d872624c4985a52db261dc4098987203e1d543a988ff1d864ccc01e829505860aa4aa5924b1ede41d403e96c11eda15bc93e954910da4a0c4cb8e8f27124a42b8ad5e1132a5fc43a987552e2a5da44c55715931257847ea89912fe2624c2d289952db261dc80e882710423cccc858987045a204c80f88ff1d865c54b3281eb131612e491198092b02459401e8997052a63bc16182a92a963dbc086968cae2b57844ca97f113123f544c898930b4a5b64799990b130e08b4409901f266600f414a953f0552406c03d924d2c4e488c4c55333902656044c54ec39ca222842b78ec2a5cf552c80d4f3391fe57842d2898d0da2512c4ae89952fe23ccc3aa982d223e4b9ac43c5a5131a1b44a25988725cd56964149148b1ef0fe481092e89d834eac45055e19e7e))) (q (ReplayFast.packedGroup 6 0x59ccce1cf451a7d414e2a89052b38323f43a696bca2b326449849159138241e2a4bc8ef292d66fe8b5893125d166f6c54921f321166ee09f85a7131d62565d98989173e487cc4a59b98b322622880c85b11fe4402cdbc7e90fe22692cc4c8433311636e16498dab36b1af4baf556b8dfe55aa9fdc81727f55dde4859776b3673cd440b82989d43264475082c323d166c647f8857293566be9028d08b35b242cb8c59ab8c7640da7f6d3731fd966a6412910c9fef265c12a8ff6ab27564c8765091904a4242ab4c62b2ad1669e1299432b34b08e4b7659a3932e097cb7d59a19e1a3c2a82cc82920b155c6ab8898ab01747a4c054f03872a38fc7208f02ab5356a4942595fa44a657accfc11932c166764cb838f2e8f5d1c4cb537d92624df4494599b9cea3aa2ccbc931332d6666a2c81cf03ae268accbc7972aa566564c786a70d8a4b22cc9c6c70db2476acc8c8ff0ade225a9e2c56f278941ee83d998f94b62342cc6d665042a1402cc5c5ab331323fc46b5987931e45749ff81b325055376c088d291a7a4d1cb398f991a22349469c94dca26b263c10a9134b30b3dac8349668b307217447f96bca553187c8f55669aa3e59a2accc9932b324aa2a31cbf72a32304ca31553d932a1d0ca9e5283931e085494159818aea15cc8da529192164a42734ce69222239e473892a89cd339a473792a89e43262c35e8f20b2ff12e44098504b2fb2644412874d0e424b2acbdce7b1ce64aa2c7fc9951326204c3c18fe90f824522be5cfa72f954c46804932d177662a45fc931131fe262ac30d86113114a6e3149240a20741d43ea58e9a62a63a2a94cc052a513b167628da6b1a7261c03e98d2a4ff49fc4c44f079e0e440ab8ad71525855a7625f9240a3db266483f924eb14b20a4c525543aa86487c4c4524ba0ea1444925568993321e5c8b9591f902e1e5cc8f572f93322544b97560f9022583acb6d18b072a0e129d4c27d275226644c5996d10ba1e1cb44596da75226644c589330c561ab4cb683af23da0e341c292ff2d3a4a6cbf859798dae4f429d4d3a91316189c31489950f0652e4bf853a9b2da1ad49d4859906660ebc963842b071a0e12cbbc98720623dbc03c96309d1b3a349575975a09e5b72ca6d441329964164c3804f2c4a64147e259738d6a4b1acb7c7230ec64982cb8c821219d65b6cb6898b32e2189c314996eb2e3265c4c586ad097246bacb7c99529725fc2cb6c783132965ae77990c0b2b3265c472884332b165a68719346b2cf2534a50596587120b1c8f45095a6123e4a921d2432129658e4ab94a0b2c304dc9c68188b2bf52cc7b5595d9efe560acadc6ad0ab649aacacc9970aae22ac8c459579026409a793c99713163cf42ad8943096e46249db8f26b2ab1c04af14f25931615549358f2525e543064cb93ab24de5ebc86059539e4e49baca8d4b926c549464cc862b12664942ba4c9872c4e5d22ca7c6b50d4940e611c9038a2972394426914ab0eb32fc8d38cdb30224cfc694980d269a61d2ca6d9052495652e08381151c71652646f88dab28f0734a755945a6124152ca1c99510524882836c4b920d959de31396769f7b053c7de571f930e0a84b8f901ab283039c95152e5a5b64b9451d898cb27f133481e871912ba1f6ac0ed4b910114a4e26487ceac5b1d34b164fc9914a229c7e44f958e461c847ca592985ea0b8c924593d8d5a5da4963542197ee5084c3d56ad872a475a931d31d243e62a2752d04f2ad55bb64c380e12dd951362b2944c9d433a847529262a5134a246d34fbd828e3daabeec62b0d5a4b1aaeacbed17ee57544c55251a4a22974927592d8d5e4b1abd4cc21202d42065a18b4101ea42029d0c85d119d4206b0a908131e15d2607a8f6eb2474024c9153ada75a2632becd7d913293ace8e093feaee32934bb8593999de6032845d77930f564d6aeb92091315439eb3c90e6a3eb47d465b539d84224e72970d411096e4b82c91d31d3151626ec4d8988ae535ca4467569d88565a744cc5019932a1e0c80c530f813e522a9f3c98f036602949ff4ead8ef23ab2c68c27f31a157765fb95dcb14b13343ea58b19322333490598b0b2631b442d29450a913209c4ad86e124b94066b3c90e6abfb236446985a91f6d511ea2395fca16742cc80c4e779ef618440d054518d5e1a92c1ac81330694e4604f9402b24b45ac49992e8a1b32634368861d21b163c6c788b42a11326444189088aa03264439088312a0163a680698e9262d45562409154b0433b6cc104fef9a723fbaa6fc6ab0a09648636b9920a877253499b5867ad0e3362c6fcd3b1fdd60e68999034a28306bc8a0568184425cca86cc98d0ace19f486c504da09a2642a21cf7522b54f169e29442a7674ed49d98f6cb26712d4c99585f8ae651242fd985f1ee14d6e5a1912b16814d3ea6a934eb24f26443908825217e649aaead1f931fd47269e291c91ed9649eb8e8f6ca39311fc36891c8aa1354fc7b750bda8921c7c9e24ffd8ae65232807d00f1ff94a462b992909d63263c31586af245562f62b48898a7fb1c64b8c581b930e5fd44148e5130424fe49d558b3b166606a86cd0d9143e4ff2bddd5dd30f5617e304860b13493e5e4c586270d5e3e5a994cfff264143466779810b02734749b6547980fa4a72c80d9011a215ad64a19026a9f3263c09994f8a00b) (q (ReplayFast.packedGroup 6 0x3f8c7be811f1ee23fccaf695ff3179684ec989a131efe0434a16903eb4273dbc03d917d2f6a6002bfdd7fb25295d660fe81eb132a1e0c1cf97f10eaa204cae8901d2d72638c7bb81090aea3db425785a511fe5d644c586af2b025da497c98332f3e51443e687cb31de5b64363889934265c6494688b3208d69ae0279626aff7250cbfd5317aaf2262aaf0c2512bc16106313885b30815756a788bed1f86402493195d51316403498b98432b623e04aa15677acee262aadbc995133256dcb44863d0c7652e2d33c9950f06699ad34c6292971699e4ca809f130e204cc7e5a658d921a92bf0c1072fc1698e1fc91d904be22b41ac5a618eaa3fd2d2fc9870dae511ad2ececd1d9e5e6441292caa3fb2f1c5e28c171832610c34791fca3d70e5413e902aa11f265c1fc9865319e423c0868f6eb19f265c12e98cea24b263c2cc9124a817502c8f55a5b8432083a738d8431ce1696612c8296b4af59ccb1495a11b3e60a2848c74921215f36aa4854f2f9969560a182832921694e4af89512ed54bce0ea92f2a847262423794989ce34824ad8898d1ef65e3c7b755e3932e210caf14e799cf239c4077961d0a0540d623b860320695f0e4c497c3284562f645d98bcb4a347040d493e4b49f3ebc258878909964a6ad26c743347d692e8e98233289569264cc895f12ba4bb40d4898cb48f13143f187daaa8f4d4c7d2900b265a2eccaa38b9eb48b163cc845a4392ba1c8444c5669814600bcb345a41931e1664d1f87530eaa67bad1fc599331d4166266895d20b168f6d1d91d534721d54cc75a3b90b21d4c46c5a39a3aa447c46b50e5871a23fc8725815933210144cc842703524bb2a3ad475302a550ad1bd1cd07dd68d63a6858f120a5ca2d19c58f10ae23fc46b5a318b1e23fc46b55dd8352262c5f695dca12342444c84f8b84323e2a872c39f2dae43944c45a2f9eda1c6cbc15a29909a68a2d16c9890266626ad15c8fd31ad508e4c4858f1e16508aca9d22d1ef6506a9dbc989132e156c47293b723aa654a843d1d30da2421acd4d03d0e2a1e0ccd4544983625f9aa30c95f12aa436a855c98d215613144ae857328c251247b893ab0e32228ad14c93124bd689e037807925395ade99c933d181a5adad12c18b021a05f2ba4cb432e922d028e2c25d238a4aaa9dbc9970ab623949db50df8e9a437ad11c8e52889688647f8fccb2375b5ccc788db071a646ad0fd3a92d5a26229a7cd851a564d34ce1934ea4b723f446759dfa5961dc47fa82cb33bd5a2e4a8968b1472496a9e4d1d304664f22d0ed665042a3c7ac09d629302634ead0dd1c12b8d529e26694a6b4331694cc45a178b1e6622d0ad6d51d89684eb8c8899116e4a32bfdc99310261abc25c97fb2445684611c804f0311683ea008f6cb41b5e94284527f931204340c5927eac77266484e9172a63f402498f54f1a9e258ec4c45a0b8c724b8a906d20d13215aceb5993dd052168264c388292191681e35395249e2b3c549d553d59eda11ec9ea4fe784fa3f9ad02d6650d5e442a7d2cfa5178a4d4c8058ba1173e278c5e35a03931a25842045a0193261e2c16b59ff932e0e844784fdb931211c47ed596bb2d62622988d1330eaa117c2d48ff4b1d363a44c553c59d9e4f12ba4c52b2e913c9e7938988ae3f0a94b8f53179ff24c5ac0fc783303d676eced898e9ff33fe498856699c6e59a2cbacecf32e93c9679289889d4b3b5475253458f2e4d12927c62b2a41457e766915eaf670ccc42e88ff2f6566d6cda8988b34b66944c3556b908e55aa975d5a51329662e09f998aaec7188c30e9762afbb5f744c7596584fa6592cb9d973131d652e71a994ab25b64b44c756ad84fa5ab2b40c31d2d01501e3c49406b26764cc4c959318c3a64c297bc90925ed45963699164ad9b5b344c755979dc2565ab65c3952d9555e63c395789c7338d471c50db9332436c975525f9332497c52a924eabef57dc4c65233a466263a8a0c2d522814986c499260b357167ccd5524ba3a6492acb7d30932dd5836b06898ea9670a24a59582d8f1260b2862c7892189506ea0d8d30a4c7498cc84571b931e06a4b8d568bad162662721ce431c7e550acfece491c8a550acfdc98f0c561abc96359f98f4a5002a6fc52729bd67deb6b998ea197478486559f5a7563dc438c9586a3374e2c4cb569d894e5a72bfdd8332ff54e3e9c78988a08b41148cd59f3871a3962cf8d62730c953de35a98329e273c4ca7b593d931e1664c9e56cf9316156cb7386bd2d9d67bec9e898ea90b2574a4259ed9efe48b2cf5c8e533114c7e98f9894a183239486059e992a21f629e1c98f278664f2c8bd9171141679ea199100b053265c6c29828b3cb46e49b8541b9a66585ca0d58299b1660a2b7acee11dba23fcb7a5175930e11ec8ba59e3826e2622cf0c9890d6a598493459dfaf4a0a4ac14cd97227a60a2ceec9890d7a54c2cedc22d28b642128afc99111fa457acecc3952b59675e73d8e6f0395675601a828eb3a7215cce059d1a062074ca9b5233a46a28dc919598fb31e234ace7c8e500722622ce6c989072a626ace5c84d2fb5541e4c486b50b16541ace4c98f239a58f4a1b567bacf63daa8a0c07122814986391876124c15e761c6979ca75b2634a1f861d2759671e4ca87992c156716695934d29aa4d549ae90b3302e4c946d88d9f2b42) (ReplayFast.packedGroup 6 0x44cc47f97d4b357262c35785a532622634cd5879b20425d8495991492fc212b431494012d3a1414c1985010f961f34bd297cf11fe683c45f88432fce15d473e928f317a3c7abf3d69d2fce4ab47e595491ee23e3ca7b8f810c0e406c7438f6eb41f23fca0087cd0f96097cd009333112e0a54d31857520365524a7b59ab932a574492483ef0c561e5c4af94512566452447f966f332e1b1c36c8755104224a4d0092af252a4784aa488b333564cccd0755918f36582a78fd8271ee13a1e02280f525095d864ca879b20425d84959506da4f239cc73d92aaa3c75f848f159f784be0a64bce99f6b373265479a8993235666e4836898b132a206479a899304be2c646848e872dae0e7c1c68f1f2f4a11a427584f1277e2d0cac897690ea668faac8cb9f132a3ddcae986b51a8a1a94ac88fff265a4d4c998926317fa4ce465b94f117f247dc99e82c91b723ddc6cb998f234252e4af8898d180a5f8408d98c92ef23474a0d8bb3202e487cd1999892026549c6f28d8730e956469569549020e56447c792df20363cb47ad94f7297257cc4698f53208d3c7e7bb95d30d6a20644068f1f22de49a4b649549251e4ab472585751dee5da43a99a3e9def1a94796998f0ff252e4b4e84ad0a123bdc7b890fd304d3a1e4ca86b51326097c14882992cc23a1c7be8f571eee574c35a99dd0ab623940b597e70b9a392cb2897690d4a3cb442186d922413d5e95796492e8e552473e8fb324d23d5c315861d21b6263475b840500f653ac0e7917c9eaf3d5c4ca8f772ba61ad43528f2d29ee3db4af99047223e3d3c4af894b25d93d3e38f88ff116e2282d00d6d7071a235ac3ad00d30e953de25694012be24b7c83a97b522f944868908f0a9d0f097c14c956d2036677408397e71d0e0d62b57c99324920fbc73a862b12be5abcab6506d9326097c7b590211ef249241f78e7510ae1e5c858895f125241b49c5839f02d6477c4c5506da0da5984ab696c9131541b642b921cb373264c12f8989073e66e44c4839f04be0424bf397470aea392cd31884311fe227acdccf6b20423de49248e75216255b4ccb898aaca3213c2ba9a632ca1392e4af895125d9594638f889aac97699c4c9820103f2592c4cc83f9132a4924733879b05a663f441499431e6a49cc3a987552ca2392c7bb8f6d27ea12b44c54e4b9ed6392c9cc99b89c9707e41009a671326592c4ca899907f249243cd98fd328658444c8882924e61d4c3aa96512416097caf7932d26a64cc46668cb71e6a0b4c7338d1d1a8a3794684915d1ed658f458c8e4b27322cb4a7e880d1032550414893bf13122e7ca788db92dae653c93186c90da61b745fe9519131a301499c933d31925de49a18d97202e438c762952719b233bcc088bed1f86403465f98b11a225374ce28d311a66361ccdb884324255946bb4898aa4bf45ac1fc925e9d370c6401c938aac97493c4c5564f871a0ebc1c254b7932a1e5c97558ef93260ff418692aab49f0a64a4995b6afd36834bf455b7852a5e948f48502a62f12b49fa5a6793160804d339317131a07e4adb990b130e26543578813097260cc30e997f014a029c3c195d1305a693cbf898ef0eaa52e4a5b964f1eee592c42d898924923dacb6e839f1d36594432a9800a96f265430e88132ba260b4a5b5759a23e5b72b28c78331de594481f5317b4ce07e40fe95b703d6642c4c389951026029c100931713121ad4bac898b097265fcac0906d29ee1184bd285993402237c4738f4f0972029c1008ed31dae3ddc31393df31ee3cbc80e882723b6411c49d8fe89e9f56d47d68f4f0ea652e48a48f7f2fc25da47838f7131ee1a948128f2f1276411a7a7c599132a12e47d586b5102656d47d6874d0ea652e48a489912ed24be47a786a531de41d47978f6524926054a1492ef12765fead00d317131207f41009a6703f256dc0fa81eb3216261c4ca80a7014a5d644c5906d0b32204cac097a5196e118425c94f70d6a65fc7d58de516324024996935326622e7c9318bfd267235145979a0103f207f41009a672b6e642c0fa8987014e4c5cbac898b132a262483696d90b3232dc409958108c212e4a7b86b532fe3eac6f28b1920124cb49a99331173e498c5fe93391a8a2cbc7bc8e3d04aa5da4c7b98090d4a34746838db91e5e48143c18fcf203a63bc4c88ccd104e2084924981524163a746cb88ff1d8a235cd1c8843305a4be46c38c052a3241d43e2933d1fd24d0c49d90e3208e4d1c7c394d5283e5684b398d3d1a5260446778cd92a4e405cbbc989529e24564b0a98f120360e748308e91252968067b58f772fc256d47d6874d0ea652e48a48991199a5da497c8f0724161a94c7790750cd243cc9249815180a546468e933d240a1f146cb934325de341cd0091572586438c16c8d87268e4354a6a94192e923f947929706ae934c244c88b9f20126254a78804f22b20b0cba45419a7ba5de4c0490171b725062bfdc7e11fd15066a939418a5df0b948d597e505ba4efc16394eb203661bc0e792eeb0130e34b3c8384aeb355e44c55317a62e07e4adb81f53216261c100901d2612029cd3397591c7a63dc4c58987132a1e0c79f8fcf13220e7c12a98771c7a3eacbf887551026574435784b932fe5da4c04980b31de0b0c1639a4911fe5fecd0989871d0e3f8cd358f6e9fc715d474398271ede)))) (q (q (ReplayFast.packedGroup 6 0x41d479a881327b6264c7289891261a1c64b9297b503aa3decacd9506b24f42fc2d296c711fe2094b0590df0e9a4f04ce387210f2a574cb6b979f324e11fc79a827d33bd5976d3389970b4a5b1c47f965d104a582c86f874d2782671c39087952dae5e7c4c58f35324e5da413e99b6acbb027c58c95ef28c2699c733820103fa07e40f58bb31f4a4cc49968bbb337a2ff499c9519132e1694b638cb7267a33344c8920b2686351447f913d1b2e30144c68d8513162fb431586290c4e2fdc4cc8de529726544606979f119e236cc8d898917423cd440c881304fa23741c293f32642264c68483ab3166436cb99953b21c6405c4af84032a4e5bd468e98f119b261f4677911b30223f0c694934d29aa4d54b2e86270c5252e43158de51b2e36144cb88292d822cbc806931926c62e82806d00d29c262dc688936f26da670c69d9a56acbb4bdcbef8d3d2ce656846cf98292c5234e46928d11316232fc738900cb36f11fccef57df9a6234cc18397df336d60b6d3497f0a8c3699ca308993305a265c2d6965d13153bbe77792b8a0cf13344149066a9ef166435257e79ee250442628678a8c315cc0fc82011cce699c4cb94612fce23fcb8c871f132a1b444c595e91f5e514278fc8ff32a15f9e30e898ab05b2654409982d341f52e4bcf57cfafa266aac90c56932414a4e3cc9292aec3699c4cb88432ab95fb669883071a65566e80d959b30d155deabb8986aedb26543a1976ca4e3261c36b97f50bd248fa918c3b3246169661619a58aaef1b5cabb59abadae673c148591791ee237446b53c18e9a4f02733ce67131555de4ca88ff303615bcabb52878d564a1cc8b4e6790ba399c31386293356478ca5c8994a4cf499c5129270b22f645c46b521b997e486abcfd2b114a64acacd5ce670d2e1a6431386290c5626641a0833f2c7a55dab57c55b0b9955de4ca8987105257cca5c847b2aee4ac2b5bcef3275567deb2f95f29ccf2654357885d34ce265cd148e671052294c4c3809f014e02948ad99f70ff25adc85f94b89ccf2654d33899734521694a288e6710ba07e40fa9521130e029c052915b2d5e265ca288f2f0aea1b4436c942511fe42fcd0c898d2be6574c47094012292450c83a918d101a62448be895f2a2e1f1c49c99aaad5f1b6447f9a191ca223848a156b7895a5004b4e98330f9a1f2c9d595869ccf16944ca8e6734ce265cd149521130e0294053915b013e5adc357885d03fa07aca2886c70db250948f190bf343252e4ae996d711ca238446e84ad22925fa44c48509101a4f74b57979e9cf3574cb0556afaa925492872cbed31d1399e4ca9521130e027cd33899734520294053915b0d5e67dc3fc8505095a42fca5c54ad8b5e57cab23c74d2972591ca56582b92ae1b7447d982aad6f0dfcc49885d23c568a6d148998a43762c46885a67b4ce486c4cc833b067a58f44c396b72a42262a78bc99304be280c78b8e672c77398496b56b7b4ce486c4cc833b067a2654b1e8987321620a4b5b879b0f2a58eca4992b10eaa5da44c5563b9326097c50192d71cc24e247b9976913155ade4ca882924e61d4c3aa9769131555d6cdb8d32a437699c42e921b1cce39840528995130e1e5c414966d2292264c8f3957524bd557647f97f4a437699c4ca8797243626543cb9a6710525a44ca191491e6a5b8caae96b71eee0cf4b1d56b7b4ce1e5cc4996b72d723dac4c9939932f2262290dc987014e4e2490d9172ad6f0cec8b9521b8c7a18ecd3380a7243652e4cfbc85d23c541b62cc994eafab5e3c8fd95b0b37362f42b499ad2529699ed33989333725f544c959b9932a204c3c192b2afab5f544c3898b0d5e2cbc7ff932d26a64cc46a28995014a66e465b9a67312608040fe81f904be41b4d33989303f208047e899f6a0db2644666827d241627e48348db920da26646f283f91a3a49243cd960525665fc441088271e6a206468499310b4a23fc4c68c05331e5ca4c53991b2fc255240848d87051e365c4c48b9f1f6a2fb446f96f124c617fc5fd8bf728c65b0476299532d6d41b642b91e38b4a23fc46759f7932a26641fc9249104a5812bead7d534ce624cb4857d583f20804d33899531265f544149604afab26544cc924907f2264c4148f92b49b23a4d2659b9b4ce624cbb651ab8eb61d64934564bac0a3e4c86b8992aedb265440b956514a64ac2991c9952646205c4c9976d1fb9699ed3389932c960fe44cc898b0c565a244ca59ab8d224b3ab25d64b13322654b44862b131555964ca87432ac9592e4ca820103f2592c4c8874d2b223f449245591ab222652b25c9952c9654f43a18a532ac9592eb258987132a027c0539a67132608040fe81f903ea07ac12f99ab03d60804d3389932356592c4c38995014a029c04f8b2f03fa07e40fa8f350b4a66e43aa97d52c96261c4ca81eb03ea07e40fe820134ce2cbc04f80a7014a3cd42d299b90eaa264c12f898b0c56514442b99f723c6264c12f8e7507a21b444c6807b20d9478e80d91e320421e5c87296aeafab436c92490212c0a262c9848755130e5f548f186af0eaa097ccfb901b1cf2210c52d991b05224764ba397a52a9269842e992d89cf31d54cfb930904be1abc3aa8987284a64c487283851fce26341548e792fd95f56a28861d131a5f84201840533ee406ca75807b01d6073cb00924d22fa) (q (ReplayFast.packedGroup 6 0x415c5d993212506471c28397a52b5a0b0c4c586bb1b2e15bc728908b131e26344ca990b13264bacbcf88292a7a5f644c898932b5a0b2cc9b902b269a1e6c0d4807d253a689c742895f07924404a0b908f0f7a3e12845d5e704a6679c97889971b0a44f445499c530fa344488d908b30d5679e4af83c933cd4a0e50b898aa38f143c28691c6a04726344cc84fd09f2262c357898f045a027cbc489952976642c414979f2046264ca9e989322823a6c94189970632094ccd55023932a4bacafa95d2b23b64745d086bd131541ce09990729eaf3a6c4cb54bb8b521d54a5d53cb8dbe4f2a87dc13f21f552568e6842b26014f2e240882d27955446a889494b23b647435e898ab23b26549319009163213f497587953216264ca5b89992016647441484f91ffe2cb4b328989297a3b3c958953d31263a6c01c8319132e3d5c4c79415013e2ecc5dd98a9178a262c8b8898d045a450482b928302b2408a7abc6af131564764ca87991ffe40245978b1909fa647287ecbb3243e420a77bd463315958ceb198994ae73547cb9c4e4b92ae4f6a94ec2d52b5a4a74037901aa2df45dc502906e9ea741d48514f5b844e6302a91c82d2a454c7e98f8fc29e5b5da49e956c1a3d61694c389027205557c635586b7134960162d09804b3d71694b6357838e3e5e0acf6d9ed28355c764c8872112165c72abad5751a6169764c88ee534b9563e390958eb48b6424d2299eaae67085c21083a32e654d064cc924910ba0ccc92d533fa67e4d04bde8cd8aa7354e44c35713a866210cb895875a38261d4af88b2f1ffe6424aee86d12d8161d64c681a92eaa262a809cbed28c54ff64ae93fd2fcd5dde39097769e672644416871d2f324b2aaf8d5f123824f92b53c90b2d4d57c6af886df03523ccc4c555f1931a06a44c7898b0d5e470436b92c89d0f4024990500da01a4b0ad2bd3dd258540369ee942cad8316948e09451131560a6beb8994b0e323fc2d29870b387265c38188a924cd62cec59987aabbb263c61795dd30f557e63c195f8a1072eecc544f59b15a405caee8c2ca4cf499c4cb4f5d9eba3d447ac89a4a15352e488f91e2a7f30a0495f5559aab2263a9d1c2832b9553e60d494f8af63215cbd8565d92a21e1c49455efa2ce140a943c223045e268a92ad255132d53664cb884729b1486e44d8a5b113158a6482874d11a53ca64cb85591e521a24342951724dd529e76889870dbe52f441494a6a2f31c4437e9782aafb204cabe53b790325e7ac63c905318d466630192bab24f3044612534d932a5e7c8a4879929714d8e4ca956514a654f2a83c7432f3d5d8636786e913495f3e47197ceadcb159cb7251cb930e1b7c8e559df908623fc44f559b8d8a1a927cdd15b2d5951d6b919474aedb094c9ec5461902612e42855053932a0c644c98f350f1e4522858c9950f1e58ca938c9951f26204c3aa8fad22915aae47f96aab4d3478ca9090bf34d153463a194d0a14b239485250c391ca430aab4c80d2291409ec49827d314d69963539a64b3ef4f74bf4557792be1f3abe7d9cf2dae5f3a733c5a503f20804d338e672aee67dc4cb8843204e2544ab4898aa04f23fc4ca902734ce265c42195771cce08040fc90db12be5bd493890b134ce265c82989951086478c3a99893284a23fc0fa81f90402399ca3095772eda67dcb058991131a027c4c586af2ed212b4352969d28023e6c36386d92b36677a858da67132e210c4ca905323c642c4a5c5271930e49c436b981aa0a707e41009a671cce55dc4ca99f72c1626444cb96ad131223fc829976134ce265cabb8e67040207e4813899533ee582c4c896ad2a0e210c4c4936321b6257cb7a8f712d3a18a44c55053b2a242c685f898aa6c723fc9b187550ea6210c8589052b3ef26544cb88430f2e1e643ca879b14a649244c5916b33ee4d34c938990b3ef262c3578faf132e2624cfb9199276d4d364ca899710865ab485f94252be546663139198ad175a2c4cc54e5999a5a1c66c933f29ca438cc088d29269a53549aa8d3d2ce656846cf8db1264a43fc807921522f236b46cd8d8b2c5234e490d8d24a04f264c81388131329409e81387831329409e81389930972262a813d0271326699c4cb88432aee399c10091570fc21f744ca990b1f9e45244c38991104e1f04d0f809f30661a5435586b7250e23d482350279326699c4cb9761132a1e0c40990271286262aabbc99534ce265c42185a52ec2399cd338997040207e4abb95ef28c2699c733820103fa07e40fa81eb013e59749d15577930e55dc36b882932163b3476a8799099260849fc8993323a42a47b890832dea257c86d505392a2414cb7a94b92d3a3dc2a70d6d7072a235a9d1d6891632265c2d296c711fe26344c58bed0d5e665ca9090bf28a22cbc36386d9324e26449d198930eaa52e4ae984ad2d3a50047cd959b33bd4e8e5d98fa526624cb45dd99bd17fa4ce4a8c89970b4a5b1c65b933d324e26449058ccd268630145fb8c0d1bca351447f913d1b2e3614bcf93a3119e236cc8d8f35103220344098989174209f446e93f32a2e264c6849321070a3e244a691812a765ccc87198b307565f7cb7a987d31e2405c68e90e52632549c9a38cbf29c262dca6a91a71d8634449b6936f26aa34a4ce18d3b26e259ccb148d8d2b423684c1459dfa29260cc9d59332ab37) (ReplayFast.packedGroup 6 0x564e7e293092b2548c611d8329246164d6c9a9528a95f097cae556df930e013cc69521591be484a9d6c6c5275947eeb0a98fb23f646a28e4c90b23913fb67f69214a55f3c249d54fa3a556523c3ea5479930e027c11696eca6373c2c96c4ea5aa36571aac2c987013e5612beec5992fb944563c29114a13b3b5c84e8ea4a0c7262412c83952a1149a601d803924d153664cb894329b1566e30e86a72b353bbe77792ca9f6f26647db90629e7b262c25b8f3cac0f11bc78658b1b162581cc4e50f9930e027c81890f8a8173db42a7940ab20f6274c8397bd2635500674d8992b3f7262ccfd89952bd23ac4cfd9401132a0f7c1e387550ea645c47ce94b91f6e265ca3c8fa313125524bf7839f239a095495759fb931a06a4758898aa803261ca0099fb131606a44c6899507b60f841e983df078e4704c4987430eaa52e4b6f8989132a1e5ca5b8829321652bc9be8f35290e264c4cb8723273e4e64d1b56df9f6e16542a796deae5b167cb9659fb932a263cb0199faa803261c26489950f4a4704a00898aa907264c3c39482b3f767ec4c54e3d930e131ca2356eb930e20a48e55569904255a28c8c843232158d618483032d85515e9a98fa520164cb45d99457173d393613e814b2c9d6446c888986b29f18ec36b994ea947528c2835655ae1e289cb2a5445af12052c115842b013e083c4c494fb0b1651144c485db34455116bc4898929f6162c0a5822b0856027c107966513162394a2285d5217e654431486a4af1759943569246b107257c4a890daa8f315b483257259dc65c92a2dd45b28f167164c488e51f1d408ea4997d8ab5300dcad44f5f9ebe1abc4c552d1999a264490593429ebf26344cc9665131e06a47af813f0856599a7afd90b1a1226547af881725a25b5c1cf899710865cf44c8920b323a408c58c9009265a4d4c5fe9519185e62b465b9527199a33646779811227a3614998933926764cfc87184f309ee20a46dc8d45180a3794afa8d97338a3444c359883297657ccc3d93f52f16262c325926f0d764f6ab9ec74d2e794b464cc898d321634248118b1920124cb49a99331323a2ff499c9519185e62b499d89951ebe205c65b9527267e438c79a89931b7235144c7822d035230146f2966525a239344cc8f5f25a226344ca88171e6a13dcc858d091326263c11681a920462c64804991d2cca58d4b758e3d019a39cc7518e852976679cbf14ea3933226344ca88291ebe3cd440b92d12c6a3a8c72c8037312609ec14782d128393a8eb32991d20462c64804990b1326342427b96eb1c7a03344c7822d03523a8c7b78ea730d2624c13d95009d474a941fc83bf132e46d42ba88432dd6205c79a92a513160f0435d8ea304f6264447f8819101a394472591069c9b53e4c9b93e72cce2ecc726813911fe5f8c94197b9241641a4be5829130d22e840ab82cb26422f14bba911b199a5de466c987b19de61acc088d1131324d3a739ce751ce60efc93c4e739cf639cc9504e3d9c7a38dc71d8999265a4d4c9988bfd2672546461798ad267632dca93933f21c636e44c68d45132a263c1168c051bca44dc82b8bb329765f8c834829130d2057c0ab82cb17422f14990911b2ef261ec65f91a730225dd4c358d9733ce344497889971b0a44f4ce2577591fe1d3424087212ee9679e1e4895f1c7a38ec4ca882920d2679ca1992932be558d64cc8f5f25a226344ca8f353216264c4c7881709ee20a411681a92cca52ec47f96351ebe13dc4cc898d132a52ec968990b1a12408c58c9009265a4d4c998991d17fa4ce4a8c8c2f315a4cec40b8cb72a4e4cfc871880d1ec23cd44c988291b7235144c7822d035230146f296651eee04e4af995d320ae671c93980cd13223334c49920b2056262c66c953b0d7663646778bed30222fdc6068c2130f661ac6888d9729ba257c1e583bf0792505c73a8ec51ede6714bf08d84a9bb34246a2898d133206a46f28e8528363474a6e5635ac7a415c09e85ab2bce58d47ba807d344e447caf9898b119e15bc35d98930e9a61a44c8901b1d0a257c1df83c9282e227c9ed8ea8a5a326344ca880d1ec213dcc858993131e08b4b3293dd04a6097c968898f132e210c4ca88290b56579cc8b8f752976262caf986bb0aa6620ca9252d1a0ae58f47bb8997108613cc4ca84f7105252ecaf993f513161aec325864925a24f6cc41c957282d4a0e4cc8997271264ba7afc99510524d34afa89952fb220a4a9e934d2f3e624cc858993204622fc7af96d7117a4a0c06880cf0ade39447aa98831332642c4c9898f132a5f644c888292a7a5fbcbcf92eb2506029445e88bf269a15bc7288d971eee58f412980cd31263d7c684920b199a64748118b1920124cb49a98bfd2a3230bcc568cb72a4e3364677981126624ce499d934321c61e6c6dc8d450596262c35d978d12be4404a0b9168b10756b483c97a50e4644044c5894d12ae285cc4151698f7a50cc7c29168af1b26446848993131a08b44cc81a9180a37949788e8524f2265c6c2901b227a5e34c3699c4a50716f45d08999131a642c4c989952f3e624c414953d2fb22644b6b88bd1ebe22fc97587950f323e74684920b199a64748118b1920124cb49a98bfd2a3230bcc568cb72a4e3364677981126624ce499d934321c6263cbf7934d0f3636e46a2822d180a3794b329137326e))) (q (ReplayFast.packedGroup 6 0x55f44ca54f9a9f2263a861c84d2185512619e9448b3533b8ccd45a4992a26922b34c27f2cd14c3e987898ea5ff4bfc4c757ddafba263a768ced1213948de89991d301a648da8b7d16f13315cce18b9732a52720a4949579faf3e26528afcecf22bd652e0a2994aa80f1884a0357259db65c92a95c8292ba62022ab5c73f0f2a55aa98bd4a9196e265440b87432f3d3bde99c8ef6a1f7085487d5457a8ae30bc98b8bfd1f8262b45f694629f6f62b47e04ef79dee3f02958c8e90e862342a54d4a9256226245d0900b26a63edc4c5952b200e30bc99e92b11742402c9a9861d17da2feca3199091ffe2cbcc8e92e29f6f26347db9007267a30bc616898b2fb22e84805935317da2feabecd51932123ffc5978b2d2fb25e249278998afb31b5c2d289952fb24f04a28874d09f6584478c8f370c524f528c0c5a5318d54ae9588ba120164d4c998933917da2fea958d2b126a64cb47ff8b2f2a564ac49a9932d1ffe2cb404f900b173e08547d28bb32952262c35e91812a8e41cc4cc9353265a3ffc5978995105a42c44c9905321a647048058b9f0072262c8d99523095a624c8d8919aa3674d4c9968fff165e265441695bd219a46caa95c98f0d6a162c36b9234a3034d4c9968fff165e402c5cf8b2d23022654b8189990dae56f4bc493c12a5641b479b9768a30364c44c652b1a9524cc45f68bfb2672401c99e92b128c55a3e3a8968ea56330bc616898b25622654b9388250d5a162c9408c051822309460b8c1923021a1cbeb9a5f133210ac0d489952f122e7c80590fd288a265c3a6964ab4bf261cd2f848132f21b5c78092370c4e13bcbcc909aafaf2654ade858b278258a43a697d711be239c939880d134a3cdc36c976928a14ac6617898b132a18ac9588c2f13165c0c59752b19ffe4cb487e95bd27a6179c41289950e9a262c35692b1226249cc27a91b32cee246c85654019ffe4cb2b47c47d2d1d52a6a549401132952a661690071f6e263c9a9900b265a2e847ff858b165e1b5c35a9234a8035004a54900b26a64cc44c58bed17f64ce499e94631d4e498ab93c98d18064824c9357d581c201cc0634ea79ffe3a9c5975723b086390cb9197d49d4f54843148627297220a4bcf95f31eaf13eca5d59758c3a3b4c2c9854f32e9672e12d91e8a80352a48059353185e3edc80354a9932252a4c49940117422e7cce589991eae3a9c5cf8ba133962664b938995174216645cf97db265a463c80257db84f6473413e85993126085401c90fd2fb6265473393d1132a4504b1b979ea7a3261cc85899306323ee4038949f018d5f6e83498d5132e262c81397db0bde17c442793d12b765da2b93c98d3262262a7abcf572e4e2ff498b933d17da518a7abc98d1eae26542cc9353265a463c8025401985e401ca00933126722fb45fd54a9974252a499693532662532ca7b89912996399c5cf821517423a9c0999a45072a45149c294cb348a26545cf8ba1228a682c4c694e717421664a86994f0c7a52e4b4854e7930e5e24a73898aa70b266421589950b32475c199915b132e3dd40d9938522a2263431a88ff32a153de87e8bfd26724cf4a8c946317de18745d086ad0da253daa00d3532a8e4cb44cc8fff2d222cba7dbd33126722fb45fd5727a6a64cb47ff8b2f2f8e262aa4fd0750a566822802cfff165a2cbc4ca9893200a20a44c992732282574c7bb9068b39709f4c4999cb132e0e7c4fc8039131626543cb939f293e5c9c1474f5797fa4c5ca8c933ca62f4cc45fe9338b48b532cd22898b262e2654a6594e71ead69164c699311315539e5cf8133042a399ca739688b44b0e7cd124f57a996266498b898d3262262a98bd4cb17422644a54932d26a64cc44ca898b17da1ab45fd9339267a518cc988c051822309460b8c19230244bcc648687262e5434313862929723d5c7c99a4513254c5e1158e67173e04cc10a81a9041e10842138995130e013c98b9a4513294c5e4c98813203a407cab390dd075254da7abc82f104650a4d1f5a4597422e7cd229a4d1ead532ea54932d26a64cc4617900726722fb45fd54a9a952532c7ff8b2f132a2e842cc898b231e65e43138629262d532eaa394caa62f20a4af954cb985e532c80354a9932a2664a548fff165a027c5978b9f042a2e844c5858f231e5c0c617900729963e945d994e7262e68a4c8f8fb72802265aa65d33129964ce2a54cb9f02662ecc7d2933129522e847d386b51ffe2cbc36b89950d4a6254314898ab12b262c31394b9105256ccaf954a9985e401c99c8bed17f5463e7ff8b2f08f61d548c74ea7932a3a9c9969353266252a4753932d26a64cc413f98951c6630b4b3494c32fde2ecc8998bbb337a2ff499c933d2dd65462a54d0072672532e5f68bfa9d4f09fc7198ea71ffe2cb459794cb2952263c6168bb3200e16948f799e69d4f26245cf900b17da4d4c99a8bfb2672401c99e8c2d28c659a487e59e79f4a2fbc9988bfb267162569969353266238cc5cf926317fa4ce4803933d185a47dcb34989517f13a8e39099e89ce7215ca125a37a972236acf1d3a933c564d6c7098b6a62b4c54c9a539f932a205cbcf52ff8d5a4bfa9ded1832f7d3ba677493bcacb3406c1468e8c9ddb0e34b7d9582a0bb41742b785fb1dda5962a43d4332b254df613e8fbd2c9d50c67779430aa53242cb878fcd1ee1) (q (ReplayFast.packedGroup 6 0x210c4ca98531cce09f41d786af0b4a23fcc0d94510c5252e4ca8979f32362624a4991d723d66954c36834122b64084d13999ea92364c44c6599fb33e3dbabe2c9952f8a524477357c5933218acb445491932a17b4c298825338e11fcaf9511bb116446a773c99124e23b9c2f694912f8a51044cb88430bda2654c2994b923c53b9ec98898ca4e317b44ca98530d5e204cc8592710f064accae893091dce52e4bb49029259241d47339730a92318a42d29450a883264c2f6899122666354a2086af05aa0b4c81090691faa3dcc9cc94912926399cae897fea88317b4a2086290b4a5142a20d441108617b44ca98532972478aa20c5ed288218a42d29450a88326442f6899530a652e4bcf9493220e537442e91e2afff5da496458538c4e16b4a2857c5932626444ca85ed0d5e44cc4c497c52762614c2cc86270c5248cca5c8e67331e5e7cb6b88e529265ffca20961307aa0f2cb79908aa88317b44ca89892762189c31494b913221abcbcf949313121664cc788e5132e264c12f83f91cea5b5ccc1908b932e097c1fc956d23b227e4aa485d91f695ffe4c98989132a16642f693b10c4e18a4a5c998f11ca265c12f83f92f3e524cb6b92331cce08acc2989912ffe44cc84582d505a6584cb02951f2612083c86e94412a9602e472b885d23c5395eab6827f13f20a3c72b8fdb2a6a0104b0e91b71cbd422e4c98989132a16642f693b10c4e18a4a5c998f11ca265c1fc985333064922bffc5ed0c561694a284f639ec65ffa8e3c99307f2577ac36c27d2a766964bd29532a54b53749525169b13a3b0abc6c8fd223e236aa95c8170e8654aac8cc99907f26462a92ce67258d4e7e4ca8743273d65262cc9948a2373014606911b202d4d1649893449d53097c1fc8e74a9bb265c1cf899307f2097cc6d8e752a693d86cbc91a793260c6403892d69c6f619c8a252a19a620c3c6995723ae9a5c8c8365775980a5dd44c652e3997e4b8a9a7c99723b2058caa0519b9326097c1fc91071cea466aaefc99304be441cbce99f31cea577ad22d88b34893c56c4594e29d830c2caa15453a8a63b02957d2af1e295de601c9a0cb0ab61549b85811915e4b4a971d2e330215dd65f694092ee9446e5f69888aeeb41b4b91974ca64300e4bd29830ae8f0cf4ba357cb8da639b2941d03b0709441e4c9825f07f24a9296bc99304be0fe496b4e4b985e399c61659e78daa1b14c2755d5965e3ffc5f68bf7181a262c4c395d51cb647bec7d98cab37b699c90854c383523a12c4ac98700f60384876594f932e4e2494a54e7b0ee463cc6d5a0b90ba16ac1c088cea70b1e1c494587f866661fc4cb4f53a07a3d4ab6ad6d521e614e47625145a4164342d22cc0d20d9470e23691c2a9ef097c14d54cb90ba5cbab1bc9910e3a3bba81cd03913193afe3cd89949d7b3af475f98f2a7a326241c7927eb2fb23f4cbe5005b1264c24939518fb1263cd49595285831e011c94256dd91fe409ac8eccbf323942c689990b0ac9f0cccb274faf9eda3ebcb6e525d91f6255c92e5a5b8842696ab86c98d08065c32bedd0c72fcd4c160d9951a9c6b38d49cd9304a90b20c4a4252639f0647828ddccc1237546ce8d989909d4f4504a8d52999e6a4a62b3bc8fb2d6144c67e198892c2a627a923c98f20e2278492359bb9f4e66ec4c45721ae42482c4c8509ba01243f45d053f797664fdaa3ad4753111604686898112f7b5ef466a57a79f865e9a877c98700fa013c818809b21dd65e6b348f6ab1870e34bce95ad1e6a630ab4fc7552d3d672e16199caac9753ac14a54458586096c14a5a5facca1ab48854fdd902e3f72bebc42b06660e12bacc7552eb252e2b69d5490ab6265c1fc97ac9fe32264c5e8ff0a0134024c54980f2da63a1a836cbed13165d34c3d9209180a62228cdd6352719548e8b5893122ed3c564af8f1b1e2a1f42957d2af1e354dde30e9376a3672094a184f1b92be2282a34d4691e35434e201840529d5611e7b893ab308d414ec548fbf1ffd3a2647f83af11ad6736ce68e892afd42c602785f2aa8f5f2493d5129932a44a49cf57979d9a2644bcc9796a34b1ad48d2595bb2b626229ead03d2f093cde87295189e3308a40e7807b24f1508e35e9422a933119ca4c56119d0e6222756cead28214f063cc958ea49f2654412879924e55f6683a84c90996261c4c6822d035246d2790c98b0972250c7904ef792161c843b8528fa51a27d49475535af463a34a9a4fff9ffe62a4c0796d326514fdea008bbb301e43f45d09328aee35dc44c9592393122e7c90f9922aee31c1c4a1977127ed4cd699a8ef69f6f47e487293392a323edab23d8932c8d3e86a008fa0b02333c4c084ec399e23b0ac06ccf130194cfe6778ec2ad0f5a1c99f52e3ad0e336aa93d527267d6476a938cdaa02f308c80b587b984661ea7d2cfa517f53cce7d28bfca6633e949985353a6a62fea872d35317f947e69a99330a9e353c48fc4fc3a9e23f0a98ed4f117f14026804931ca65b40249964fff9ffe4c72d34c84334d145e68bc8f6c9ff33fe4872565985165962b9cd739131d5cb6313972ca8b738cca2d540bb096502a76bced71e6560164339804ac9f09f4b2751c5a38a264ad17d799345d63a67fc98e8a78b3b5c9e259098b161b1c35486a4aad355a44ca509d8f1e6162839d073131d4ede9db8994aafb) (ReplayFast.packedGroup 6 0x3ed401a95351ede4aac7c08f9f25be19fc78556b1ac7e18744cb8993349a097c18c859907f24b5c88391a71f3e5ac4ae7998f292e5b72b58c61d0b321ab44c8872111fa1d3441296b12e523bbc95c95b52a923ab496f4eaba0363dbc14b8eab00765922796c74d104a5812b6eda072a6a495e01a82c9051d681e12f833d2712572e83495caab9f573ca5c547ba8f64aaab90cd252e4262027dfcfff1f7e3e82a3dce6f290258c2c39d3552ce661cad20d5cb1c665b5cd2056699b1659a2a40d10523a64962b34cd872cd252049929817201e43fc9abcd9726b14386b1593251b165202963cd8b2cd13e9e0a58fa7258d47d66658991268647d4a9351b9a37234ec870580f9776603a9b9d3731b5d3fee7fd9356ab4356849ab5669ab423682bcbcd2b1a7d4d2e694934aa67334a469f51f9a3f24ce2998d33126714d766f2935ca657379499558179bca605a7a6d2731e9a4aca9d6cf9f24813d9e7b393acb0ff2174c3f5783af063db27d7d11f1f5d412675f9048b44b04ccd124ea99d52264a9a2c62326895ac636a96b0aeeb5dd44c554c3a9862632a65c33329955d96bb2898e9d9f3b3cbcb572d8dae5cb2a2dc0a528b53b5e76a8ed6a94f3b3476794a6a78b3b4c9e24f4f88463d3ab40c41f2d01423e847898ea72b4e544c74f199e322632947d28f132d4dde9bb898ea9e34c74a78544982725122cd4cedd335138ce71996689c6f38dca3d531da0124c727a4ceef1e923dc27e3c98701c6010cac950a5a6123f12c54c2c5254d3e867d098a8b2b723fc2d288d6b453094cbe752a7a54e264ab1ad64129715f2e8e997caae6b438c9a452a7a54e5cd4b1a54f7873e53dacbed97d1321414682885f125714bbe9cf92eeb1df406ca75807331dd504eae994131ed94bbe4ca92ef326268a44c9990b25de2654c989a291326583c4a1995b007246044c885a5131a261c11c804f1086662485f88ff30e25094c8b90a5215218a47e384b122fe41d49c798452a924c2480f92f71e6a202cbe793dd0696681c92b5a29b4d20c64cad8039230226442d2898d3452261c11c91411086662485f96dd30e2509447297cf2152094c3148fd522fe1abc9e695252dd9656e2d2898911ca656c2ed85d511ae629c42787551e594a068919784a5df1abc977928113194bbe9779165132a524c4cc9951072a00e409b8f9b084a107cd2c899312864ea4cb88995119a204cbcf5971b2e25994aa6953f2afe42fcaa4976d271965c64ca949313324bbcca891651f36109420f9a5913265e2442188ff217e2654b07922b246618a436386d90bce52e472899711f254e364ca87832f1208e4027937f072a00e409b827d075e3f3c9198ea1271a40c4877807b249a480c939901f11863c1c8f8576d90524314a5c8f92b4b308e4027937f007209f41d783192ac66964cec976d04a60b1c162811b22426584b618073061a66627cdd95122ca2654a4989992f124bbc7cd914113265b544ca916529262664ca892ef1f3645044c9809b1eea5b7c98490bf29723e4a8b2c98722ca2654a4989992db210ac74e56d98d5e261cb6c899529262664ca8813729223b9c4c38829258e189c314934d297257cc27d8ff4a2cb45944c64e9da72a261ab6cc995105216b446685af2ff7574c9395951932a2624356855b11ca166493590bf11fe1754ca8862927a54bbe4ca8991292265f27b2c311260d3c1e9ee939324a94f7e81099bea95b620c94953ada75a2632c29c991292265f28b2c99510521b4c8b295e930a652b2ba3d747132d5b56862908f303d56064099580a46310149185a15b42a14ccb6a53a384be4e8aaead9ab2ba969560249a549e9f0e2c1ff831d1f153ade3a68e4d132138d61a08e349d334004d2255a78136569c81d8e99052151d6a3a95d6ad030e4cb405121875e04dcccf811b34214ee65f69420aedb450418c903b2eda3daabd7c99712865ebc9d593b8af1b1664474978ca30f1c148c35651b356632aca3d94720354e562d29394a8e326241cf99cb24fe00e48db901b28e202dc9df4ec391fe3ff2bded33f2f7a3b0acd5cb430a762d028dec2c92379423e31385ad32594a7642c88ceab6b1664473998ea34b265425c8813234a56d2a3dcccb1322619ca3d4e5fa31e0a528dbd01b250a3dba7edd7a52b594a062d29280b163330466a98b0b44b085401c9a249caf5c84c265a658c566992aa5cf7529715c9660c9725182d39267248e472e9d5c8676c8edb2e4151ee86891f525c568a64cc862b345158d6b1a947aa54f264cb619735271a01cc18692a69eb312fc254929aa02743948098f58a11704d4c2b560f8d622384b0756f3b11a3dc2b50d6a113213e6e9bf8f9aac2700e418c825f1d365efe4fc97beafff178c2f888d6b0db61b460652c98d1a4cdaa20c40307dd4f064ae84cb278155eeabd993c9dcf08ac10a8e670352083aa71d4e320d9641ec838d10a0a72eec8295491a73e5242ccfd14132bd69166029a449fa74154983918c9e3b1c8447e88a11e3a3f4ac36d31d1f7e622a8ebc333301143064cb8843218149c64cc862b2d115246a488995133218acb445491a92249c47e78990a92718acccb5451a2364824bd457c5aa4649baa48d491132a17b4c29960b08fe574aa48d4910bda16949195491932652442f697c5132244cc2f481a9045610ac0a5964f132e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x600cbb499ef223e3ddc2a790ad2a4a6414719958532f215d407280e701d24e24b23825525e649ec202840322c63a34adb82c729a54b964ca96b10f065fc2a1fd01d2d6165363aa87532c82590ad1fc99707f255b2adac987332a013c4c485990d5a2654b58898d0c3a2574b1f95252c6a56d4d1f88df1f264c244108827329a50fc83a92e525ba3d9ccf3904723b64b3c447888b2d796656b58899529d22642b44c9990c565a22870d34b29aa3494bcb96732ece4d64c39935d1b5242cc45d981732a643827a6c98d0c3a49cc7a690471ece665483a9a672e615ac6977899713265ac44c49853273e584ac29d8531329608ec119816ad63265497789972d6218ac740885d29965cbcce9833b067a5f747b089909d03265474096b10c561ab4977899734ca3e9caad83af2d22624c3a9838d24e25f5cabd555bad62265497789912ab64bead32d6b112a2265474088290c561e5c4c992ef132e674c2cc88572d125f74c15899134ca4854494825f1c664784b7196912292624c7a893a710523ddcaf98eff27e94e9e8108f61286667a2740d6b10c5626543cb86ad13264bbc4cb89871d020c649d292fb13224e9c4cb94cb132e09f41c699cb130e013c4c9825f06323a34ab68599206201cca92947aa74f4e9cb589975132a18ac3cb859910ae52fc90a892d12564ec4acd86d5208e4decaf9914909963d7482a53a790ae5a24cde898d22824e9cb7692ff340e38ccc499389243a55b297dc7971326265c31593a504be0c6441299d329960e3494a8e8d25f667ccab680732556523c7514f619c66264c8108f609d035ac4cd88994b48341d4b9851e5871a4792b58c6ad13264bbc4cb899907f25ac41999a411d020c641c699a327465f1cbd083af04fa1664aef956d05aa0b4c8108fbd26fa4e6c08d97d7246a0f2cbe557a1a5de2654b589a412f8e266435697a108565562bd0c9911326265c414976f0e9a5812be3d7c713193a064ca9a4110525ac44cc8e81085648843cc87952f424f0a740ce812d622654d2092ef132e264cbb7879b32853a06d2097c7131952163909484b483266497789972d620ccc4c983f90d5a261cd20804f273e0c641c6825f2f5a668c9bf827d2a76577cab6903105aa0b4c810807326fa39f474092ab079639ec73794810c3a49ea906c2ad053e6502d20c9872d624bbc4cb899313320fe44ca8991104a690411c920d0f360b4c18c825f26fe40849cd811b235601ccceb8f65255546aeb5892ef132e264c4cc83f9132a2644412920d063246ac199838d2ada624cb0251ab93262664b58898713222654d20920d0e764bbc4cb914105a61ab48d5924f2f1948364cc8993132a2644412872125de265cb58833307f2483418c838d04be668c8838ea9333654d4c4980352a5a460c828520d9322265439d924f241946ae7b991ab1ed6552471a51ab93221cec41287211ee6165c7b5979f31aa46ac828520d93221cec39088fd241a5e32d20c99513222094390898713324bbc4cb96b10666264c4c6895d34821e6c3e784cb071a4dfcbd190211eee5e6447e985d28616906d2096b1133210ac4c6861d1de969064ca8991104a266497789972d62264c1fc90d70e9a0c6412f8e75132e264c1fc97ad1d02690277ac6ad242169064cb833313260fe418c838d04be441c8d3903b2a6a5074168979ab3af264c03999d725553cb6c0b90b2adbb605c8075873a6963494a6a979730e54b5e4c9831925ad5ac69778997132626641fc89950b325ac44149a4d0632097cb6e879b05aa0b4c79696051322624c3aa8753348253fcbb499ef2042573c7bb94b909923bd487556dda5de265c4c989952d62693418c85991332441c75491a71d5a5b74b6b998f0eaa1d4cbb4952e9deb4eb495591c51de95ac64ca92ef132e264c4cc83f90d5a261c18c825f2d6201cc75480e125561e6c7968e6f1322013ca4086270c521874a5c898d047261149849272ad63264c4ca9a4d0632261c4cc92ef132e5ac44c691411d561e6c1698f2d1322681cc4992ad2712540c8b2901a9d57261cb58898d1332264c8a08c05132a693418c8b2f280216646dc8d450d5a4bbc4cb910717da3ab4b098d1d173e3ffc79b8bf7181a5b74b6b998f31261d543a687532ed23aac19e833b32f24842755cd09262e482c666934321c64bbc4cb899304be0c64a7f988f2c26266496b8f9f220e263411c83f9132a365c7559769131a32dc4cc8d871efe5e3cbd4977321a24d2ca6a935526ba42ccc0b93251b625d9cb39943d245a3bcca5595490f324904947980320ea3a4483054818b3266f4a4090eca55b26543a9875531266934977899705a6261c4c6914104be0c642cc83f90d5a55b4b6b916520360a5ca81926920424e6caa4811b255a547cc9e5165932a4bbc4cb86ad0eaa1d4cbb492112b9f652ccbc5a07930e013c11c89932282265cd26825f063216641fc998f292e681cb6e956d255627e414780a9015e40147e256dd932e097c18c83f92db93ab64cb825f06320fe44c8872111fa1d3441292b92742646c746953523066752b58d2ef132e264c4ca9a4d04be0c642cc899907f21ab430e963f2d620b541698f2d13223ab4b6b998f31261d4cae794ff2af63e7ccbc92ab067a652c7554ead93264bbc4cb96130d5a187412f83190b320fe4d03956d23b23a344fc9549051e) (ReplayFast.packedGroup 6 0x4ac44c4899524a2674c4c7809f0466415c4c8804f0f2e1d0c85254b586324b5ca5a80bd329663bc47f93bf31265af2a5ac987009e264c1fc8233013e097c8348f61296a521a958d6b1130e50544c4899524a2674c4c8898f2db651e44c99141009e215c4a8879707f208cc04f814d028a0524a8f92b120424e247bc825728fa0c6483495e128664374a7f95932f0a53347b780e501ce52d4b738f7f2bd6665c2138fc6adb7261cb5894151312265492899d31322013c4a8879713260fe44c78233013e26349a286232db641f49f590572cca0c6412f8e332b16261c04f83e1036206cc1ef91cd296a41a4a43558bab8e109c1eb83d925ae562c73a94b51f3e3f14876920726120c9c83a90551f8f097c1fc9123061e3dec7e3507d8f2e5b6cce9899113260fe4b58898f029a05140a4902125ae469c18c825f1ec241a49c48f7921ba41f493650a5817242949395a4186060c244d1510d92ba2644cbe872111fa44cc88680b72b255e163ec978526126902928c99307f22654b588987282a26244c78233013e0c6412f9251009e38cc8c893eb20ae680c87b914128f2109c75c879b05a640841e595cf1eee046c80d940d31261d0ca5c94ff277e5f647b780bd01664714ca28fc4a81b680cb58898f24a238cc4c3899322824e248c894151312265404f93eb0466415c87b84271d7223fca3c82d32b9e406c12f831907f25af4421940d2d62261ca0a898911d2163ccc7540d8b1e646c1478035017a54d49554eb9930e264c8a082191c66013c12f831907f208cc04f92d7220e4bc4a5a80bd1d72434c7e283272702458c14788e92819680eb58898f130e08cc04f919120ae08649f592511b2e38cc027899304be0c641fc8995282a26344ae9a030f360b4c16a8d45239a573c68e95c7084e40c4c7797bb31261d0ca7f93bf017a02cc9558fc521da39bc1938f6f06124e02bddcd092d6230bc5978b9f1ffe50048728bed28c662b499a8bf72f765a1c8718ccd30ce45146dc898921c22624474858f331d4386c358d1121c22394421917aa1c3361c8705a039326097c18c83f9130e027c88391a71d524bc4a5a8eb91f8a43b41949a031fbd63be4c9825f063263ba818c9870e424584ac980b1238a40c2d01da03216e10428c8d6b1130e49446cb920b131e38cc4c9825f06320fe44ca8db91a122cbca009415173e3ffc8728989185e05340a290211ec24b5c8838ea91ef20cec13d8bed272e578468e946317ee4cd46a298ad2322333496890e321ba3ab43a18cb729fe5dccc4790d120fa263460298d9181a5d34c358d1130e666246c34eadad62261ca0a898913260fe418c825f131e4944719814520423d8419d827b21ba0534cc7507d8eaa58fcb21984b2ba6132c9d650dd91ca23a4a4b999aa323261c027809f0e9a23f4159919121ba038cc8d9534a4a326544c888250e9a49443cd9272a4a326544c983192d62261ca0a8989131e08cc04f92d7220e3aa4928899111fa1d340a6919120fa3ab2928c0c120ad3f1e8b19534a21b26443908825130e257488695931f8e46cc07080b11efe47147b74e579cae4db2b34cd872cd15ac6b58899524a220a43c1881322914386c3990e11b4d3c66c478f19221149464c392512d62265497789972d12665411c99e31f9e5ac2cf1c99133c64ea402793d113120e3ca599471101e1d0cbcf547184fa00e4a3899cb01c201ec877924d272647c480f5995930e66544c8804f24a20ebc9778997132a5ac44c68e4713120e3c09b895d2c821874b4483330f0600e4d0f827d30c2107c215842524fe3cfc84a861d0ea61d5446694b91f5e45fcbe65095a4e64254ac4979f32de559cbc0828b10220b1c16294eb2b4e534c7c481091e9a567c94788f52a0a606293fc9952d621e0cbf8898725de265c92889952d6226347238989071e04dc93f9995132209f41d7939f1d4240c4b448333343e109401c9861237a590430e87530eaa2334a5c8faf1eee5524be6954f2cca0644c829259064e65dca698ff732bd6656b5894e91329391e9d48fcf13214946b58966d132a5ac43c192ef132e261c9288e451c8e665402799bd334a51e403d823921de0274c228f3f212a407c80287530eaa3f64bb4993d13120e7c01c829104aa3dac7ea97d32cca48aacded2ef132e2634cde9a672d9966f6cde89952d62261ccca95b500724bbc4cb839f21162634b2094a50c3a49440708e471c8a38fcca6964b31261d4c3aa94b92c063ebc7bb9549271e599410f822124b26414cbb832927123dac12a8ebaac972654b5887832fe13aee75d964ab29b18743568599329a64149848f92b37b6654b5889890d5a261c92880e125de265c4c6861d337a1664c829309203966564ca96b129d22642928c9952d621e0c9288b2f2802261c4ca8db92d6248149778d87132e6654abc943f1a3a35149728cb72c264c5c1cf920b237a341cc4790ad31261d343a9875533963334bb48f6f268668948718c2d268e5354cb989952d62423cb1a59739b2e4d549ae90b3302e4c946d897672ce650f48689773315a3cdc7ff8ba10b3265ca856d6b1132a1e0cbf852e5932a5ac43c18f3ea87f3f3c4c855b58f063cfa92cd1d304664962ccac987132a5ac4977899713121ab42cc9995009e6934ada8239287e4c24c22907500fa4be497298930ea61d543fc994d2972)) (q (ReplayFast.packedGroup 6 0x38cc9c4899304be0c6488392bf0616466a82cd6b1131e5cf40d494fb1312515ca428995105213344ae963f20b24714b58898f132a515c4c4963f20b25cf40d494fb108657a4a1351c5932e4d3479a91c51c6667547ba87990c4262949d6927331264b5a8e2d22120f61674ae952d79326097ca7f92d6b3ab264c4cb825f07f20c64a5c91d52c0a663c8d391071d52525c9c4999b2a6a27e4cea52d793260c641fc825f25ae471495582d30622466eae78f6ea0b31e5482c54c19326097c7198995028a53048108f61312652e419d919aae7b643ca2b56939b665a4a8cdd43325254f3e36686e513495b768df96dcae97618ccf6974aad275a4cb6ed32b2db95216a429457132220c44ca874d0f0649caa42d457132220c4b58898f13260c644ca874d290a263411581a929f64f3c4c48133042a00e4b9991352b8e109cb02924f2336265c8af88fd283a447caf994d12e7a3ddcb6b915d345a094c95382cf051d4f3eb58898f290a26340d494fb132226543a6945722be23f4927911f2d79601e4c781a90456264cae393eb029240848d39918a90b26444ca945722be1c8447e948512ba4f043ca9806a33726248cd93ce9f8f0c1c7e353eb931e05140d895c6a8af5ac46178b2f130e50545cf8fff280243944c78233013e515c82b8bed28c662b499a8bf727d6494488689950f0635142108427240a3474912937f009e482c99f898d180a3034852874d0e861d4c3aa8ccd25a232dc7d8977332724d1cd0e9415131e10ac4c488e5108668c2d0ec9971b0e4424d0e94d530d5429691296b1131e261c119809f28ae415c92889950f06013c852533fad6226544c39415131258fc99f95e929714cfeb588987131e08cc04f945720ae26549288783244a013c8525457ad62261ca0a8989221a263c2158995029a41ec0a4814524a21e0c2108427244a08cc04f9457131a51e499f98930ea61d547d89a5d12be255c4a699d112ae257c4c489870ab6250c47288432ca6235c90a888d20be4624b34927ab3a3265cce896252c624c2483a807d20aa65e43ee97bd04aa50a4a4b8f8323d253ac80d83f103a60d8483b5a5da4a24434b58898f132a4cfcc49922528ae2634a3c8987282a2624215814d20f605240a28783009e08cc04f9a5d31264894b58898f131a51e4928910d132a1e0c210842b130e013ca0a8989013e156c472884311ae485474488fb2ca6417cbc2910324c23e5407280cb238d69764cb99d12c62564c881807d2f7a65e49c4949704aa697293dc4b91fd1674691296b1130e263c4cb898d28f2108421389eb01ca02ec05a93bf05860b1c80d90d333a2046493d57bda4a25ac44c3941513121af4c1b8fcb207961ae6c38cb71a8a10ac6dc8cbf30d65ef4a1e96732b424d748599817264a4ae46d851c7a036434ca61565390221afcb29533f932a49443c194eeacd340848a092f0b4bb47a4a19901b07863a3283dc8e90e8641eaa2bd6b1130e50544c4963f132a515caf494b8a8af49444ca878329dd443692896b1132a263c4c3809f046650544c4910d244a482cb58898f1c6630bc5978987282a2e7c7ff940121ca027c1198bed28c662b45fb9251132a1e0ca2b92051a3a4dfc0278989029605146dc8d4534ba263460281a92bd64fa460682192cd223944749497132e361c65b9527267e49444ca87832c154cfe666977332724d1ca6a9a1d30d64cfca1e9673238e3a7c4c68987009e4504c698d971a0e0ca4a724e9fa0d265e49c482551d3e50ccb8089512b254436850910d1319539688494e4b43b6874c4990a4acd32cbcb588987282a2e7c7ff898f17da2fdcd2e8c05181a2634af592251c6605146a2814b1b7205349058c2f28024394a3198ad132a515c92892051a3a663cc49874d0e861d4c3aa8ccd25a232dcbb99939268e59a4b58898f029a052ccc45669932e361ca6a9a1d30d64cfca1e9673238e3ec649988572dce59728e3c997238e3ec4b345a1dae9a632406280c3277d69764c396b1282a26549288989221b58fc3c195e9297253ba8e3d1413131440e4c382332c4a58c49849102a0bf26248ed86b920be49aa912c991132a49443c1960ab48f1c844129a46a573365cbb3585b8cfa616a928d2512d62263c215814b25724894b278996a6ff261c04f832701ce5892912d2512d62263c215814b2572261c04f9437036608cc8259225214226344c9937f32f2094c810915b2e254ae6b58898f24a2261c04f842b286e06cc119904b2572471c95c910d132d471e4cb833313260fe49bf83192076668c81091c6a21b264439092512d62263c4c3809f132608cc2159437132a20940a590a1131a25749e083331d6e0fe482b9415131258fc47e88e9221a3bbc75f87952ba647547b99a5d343a4734a158257098a4a04a3e52b9a4a2261c4c989910e425ac44c7809f0466412c2159437036626540a590a1131a4f048e09057282a262447e88e526fe4734810915b1ef24ae4b219a5d2cad608e6d88d25265658acc1190b2a5732644412874d085616742ca88c523aa574c95c8eef09963d1c3e79411208a465a928d251132e210cb588987282a26244729a30a84f52e4a135a41b4824a5a928c99513265ac44c394151312263c119809f24a21e5cce9895110ae2644b6d81a922824ac49f5905721ee696c21383d707b252d4b588987282a) (q (ReplayFast.packedGroup 6 0x156c8cf942333da48b416496a32ebe525c7ed5a4184b26902b59d6b3258159464c68b19265a3cdcb2898fb1f7d597e4c486bd2cbd59466028b19265a3cdcc9396511f4165e6b2a96e51ee1466623b9198a5af11849f74fbf9f7e426ad2ac0a734a966aec6498d9319609642929a4ead5f180c23496aeacbf1674b2f532f9a3a4cba7f6c9971b0a44f47f64fef9a3a3fba913c38f0696489a721cb2f298e2ecc5d089891632390ccd592d6b19b1c8c7f84e4397422cbc58c8bb3298e390cc6658e9b3da50f28f7cc0516322e848048bf7181a26344c4974d31663ffc8008edd23dd57565978c0516323a1c5f69889131a5754c7451998a4a0b2c8cc5831897260c2721cb2f130e390ccbc548596325212c4fd63d344d5216a42989f29c54c7698e8c0caaef6914a3b519b87526842985c5a1261566beb1599af30254fae4c991db27d53f767ee8994a5af575c8fe98e0a90b538c90f91fd17425212afbc98d098a19fcafb53bf90ae3c728dac95d0ae61b44bf3538192161c84bfa856910ba620ccd65413ae5657a49e394129ec304fc1c796792fad4faec2792bcb13f2d0c5a096150a6a627ab26c3f905e25932ae7d0411ee1637e1f9840322dd630694398c1134551061f99440b157263c36898aaa847508c4c44e57895a1402c09d36f30253d167a297969fdf3fbc72b98dea8fb23fcbfa56f9931e58f4a174e339c664d7a7c1d1091f063b12c54c255066a6022c03c35b06be268aa9ec995105254f2942d861311e0b2401b9284ac1b1ad42cc960cb0c3369c6d49195311e0d8c07898609c67619472855d98f36435acc2d7a5330939362158e4c9fff3ffc5fb8b19181a5d34c3d97252bb14f3e4d183a92acd39361998e4cb11b4d4c8fc4f89871a09f412d82c305313d461648f50aebb26543a188172f3d41ee2c7907a9e770c4cbce56c585925b442919a4e9e973d2cb628f3aa11b369c6d49289117622dc444904721195a0eb41975d1edd39b626190c8ad07261c0779682a79b01f412a951aa59b22c48ed4f3b8e323cec966589bac2a5b42c30c0f313455ffe7ce96f6ac232eccb085135963244d2a63cbb3163226245d08e87298d3d4601b94f6b257506ca1e4e499c9264aa875c9950f06582a8f9d1f31ee144c64ca878310264522a63d889298e44c289ac987165a53f498f561193122e7c90f9610b16362c468854fb920a163cb2a5979b1f64c52b6ec2d305aa546aba5d74b2db944c658c988928aa3f0c8988ee1235154aec7d99ab33d94166482884d0e9a239484f525391ca163c46b55d9a3523f0a72bce5733d94ece2b9890b09021b7c84b51ed932a1e5cb05509ba65a426ab1cc0392c71601647f8999132e213449888e32d8e60142d4907f23da18ccb7393b30dfe26644cb95d91262224492954159e665462b9ecfa52e4d4e16499862312a64e12a2bd4572d162652bcdc2c92f3551d67389474b17f34c4699961706161fb4aa198bea2974f7412f89970ab624c48a5568b93321e5c42b968ab17f39c4c5f51cf867e0d048e75a478f06691a8e7c98f22ba473a7c5c3f51f15611e2ad88e5308d64fe4148783327d691e4ae9a46b42f2394d0b56778dca20bcb3b5485a9e25d32793da5f1e4d4c966dc9324a8af515cb3694849e573cac8c2525b8e9a496ab58c1d3328d5216a2b94852d62263c4c9899510525cf4a0a8133042a41644cb952b1d7e0b4c9bc9979045606a4a7d94f9226a109c21083cb22ba581491091491eee046cc4987531e6a57cc01c84c921d63d44bff88e52dae23744709861313656b49e6819329d639b47c4895d311a4f3abffd7ff132d65e64c9952b28ae5214b58898f132a20a475f937905aa0b4c4c699791eee57a4af953cfa79e490aa95d059132e5ac44c7973d042a04cc4c9948528ae54aca7c8427084238cc01c8319300e624cc5496b1131e265482c899728ae5cf4a9598070ea606a4a7d94152fff210c41499890bc25ffcb7c5807931e26540d494fb108620a493987990f2a5792719c99528ae20a4a9e58a991ca5b5cc4d98a92b5954aec879456a38b36c48df5059ae7a515ca428993132a584c414953cae7b264ca4296b1131e2624b9e822b035241648e2899707f254ac719831904be601ca4b925728fa0b4c16a90212a3e573c9c493eb02360f2c736953520364aac7b0828ea8fb264c4cb825f06320fe48d38ea928fa4e24a9a5807ad62263cb9e81a929f626244ca98070f3223fcd1e5807ad62263cc03952b290a38cc8e2899720b25cf40d4822b28ae264c4ca882927020f2c16982d52042547cae7811b1cda46d480d907521d64efcc499272a77f264c18c898f277e3d8496b5381ad62263cc03952b238a521482c973d035253ec4c49457132a4e0426488ff34794e064cb898f132a20a4875927313260fe412f947d060e0c3c18583191d52469c2108427035208ac4ca9893270253fc7b7919b02320734391957724e93d8605480bd20ad601e4c991c5132e097c18c96b1131e521471983f92e7a06a4a7d822b1312515c4ca882927d6571cc0397b920423d840a6879712a2469c754947d1ef209ec19d921511ae5334a609387286623ecb738ed3080a67a4a2695510fd2498c7e3552bad62263cb9e81a929f62624a2b89950e8623a4cc7859d0b2a54aa8e2d6b1131e5cf40d494fb1312210c4729a30a337) (ReplayFast.packedGroup 6 0x2cbc4c384b91a0e30bc58c932d131a301474f885d10ae60cc9f89149196e20944c88ccd1a3a482c95d986b2292264c35e84b93066265c42e898711fe0e7c7d0900d250245aca16928d27ba62f43e092c2a503264c25c885d3066265c1cf900d11fe3f5cc7f98bd26bd61ae5cf99231e6e3edcc5693432ee665a486894d5287a59cc83b962b1a4a6204a3b9a45200263ecc354e9faf7a35144c989950f06440cb299a17102648142c7921f11fe12e46838c2f1632235c47488df1d3e26449059281173e648cba18ef916862d0429f853d27d6209c8a44f4790264b5cb21500da01a264a7d0c15d02d2599a95dc9930972257c3e1902f1fd13be66c38ccd265a3edc9a18cb71e6e62b4bb990d12e6a53545979001348a51dcc4098872ce641dcb158d1d1a493ba64c987832ca6204c35e858f0972180c234919f1dd23be495d85391f42395c2a793eb2972209c95a5281902616fc9f74e9f932a264c3c1960a9ea720944c687831efe3d4c81e93072985403681f903d20193cc66c3899725c650f4b3990772ece58ac9ab8d2526ba620480791bb302e6384b59919531e15d0e4c9858f11fe5d0c49988572cba233c79892d72dcd3e862348ee91df23e82b4bc6bd0aaa16e4b4b8f70a2075ef459788ff1326341c6178ba122063a7c90591c7132a4a044cb8d871a3a48143c190eb1a8a33347a3857324122574af49407196e626c4a08d97322a3e74bc299ff117e53bacffce511ffa3d54cff8bed11e647e49b28feb3265626e4c9899522063d1ca038cb7241243ac6668d450f06481468e9281132e361cbde8e9f238e482c5d08b2f1a0e30bcacb8d9717da47e658c932d201243948fc9007268665a4a6a9463315a5dcc868943d2ce64c94bb3962b26ae34949ae9881216651dcc0b974d2d66626ca784f47a206264c8758ccd1a8a481468e92811b0e265474f920b16322e8480497bd165e261c6838c2f265a3cdc7db98ad268665a4a6a9407196e5dcc868943d2ce64c94b158d25310251dc5f691eea80f1e0c3a194eeae0351dcb8057db835226344ae85732382474cd2597daa57359cc95c5281932a210c9409425280d5ba645296e8a5032fb46838e9f2416265447f910329a232dc6178b19174240249968f37315a264c42195132f7a261ca15874d199a5dcc8688fb72a4e34748719205287a3514b398f99165e47bca3b98811a4a58ac6cb933ea85763d4af25701b10250f469294e5ace658ac992d2c726ae4d7499290b2b1a75b44c9f4e9f932243ac4c952b9ac5641dac58cccb316141de6c39076a207264c8e38857132a509488151c790262652881c99309721e1c49992011f616556caa8996af0b235c4698755223d3a26458929eaefb4aa4bbe5077a58e4d5c9ae900f264b605c9928d9728cd3cb6ad092c71e595ef6c858992a47746745098fccaa731c8424088312a7248ec8e986e90d9e433cc48581f9266215c9b3965d0c5e607ab34d7a50529462636b9769276160b6313982ca0bf474c36b93feae0b2624472858f2e094436bb9947722d264e492894d51a124d54902910cb3a359ccc099a5daece519c6d69312b0d7632c9dc5251b10260347a29250b43b51dc91259d5932a20a4a90972d33a94c4e9ac9325262548968b49881301a3d1491253279a126202932c93f24c95d964c785992ec961b67df986ca6274c4c99390b2ab5350447b885670cf1608ec4093552ece608aa2dcdad237d603668e980ca80f264ca03951322e14946a6a935524a167b66c3920b33da2fb4cb4946329aa62b49aa977326ba4344a2d59edafda4a84cf682c92b514896a6a967324494296b399813267d516ea1e945aa67f63149ac935d2166605c89e96b2a6ff50f49ae945bace6516c8595225aece5684796d5ab2d663cb2886d43d24a34d74b39900f28b75d9cc9fd6b3302d4f2e9e58990a33311a48cc4ee39dba3b8cc9f5053a7ee5004829532b9b664caa992cdb3264946fe6d991beab5736c499550ff9b6243fab59cdb126494d2e6c68d9aa6eb362c9ba53139b724c4a9aecdb926b94c9e6dc9326b27364e49a5580db01a4d2a871d0e326954d1ec9c9346a69364e49a451f7b01a4d22c45d88b23ed6276c4e8d12a36b18748da5683ad06261abefd2a12fbd4eb69d68994a44f489c4c4550baa165aca8e7ca05239d6266c4c89989f133e24ad558afb15e263ab06d60d131d616ec2d898ab06b60d44ca5379a6f22652b29c8e72ca567e631999f89c7738eca2d55bb9312163cadd84610bd6174c96c95492e514a9e4cb97ef073e5d1c7b55a2d932a541ca735489920652229d6d5d3104a5e6493953cb8e9a20949e586df256d499640c88e124c962964cb825f07f20e7cba397ef204163a6c749672b3ab18a4af95427abd23f1e4ca94b90f0653bac57c211315d498ec5b8d9b3026362a73cce79132958863a987550da25882a83c995102e541acf4d8b730253b4e3c18994ae9736c4ba55a6188be11d4d3051f3a3e6264aa89c99312861e34a89548597da2c645d0900917ee2624a42898aa98367f48fd4f0f9312262c4c989430ab65fac7879184a99b26543a6957ca9c71af440994969f4314dc95d583b9312264c4728943292d57c62d295f130754b0646e92c0a37334748dc52c191ee68da7edd01b29ed5abe35e96aea92f264c25c8fcb306e40fab51c9890d7a)))) (q (q (ReplayFast.packedGroup 6 0x62b465b9527199a5dcc9a394d5176630148b4937f287a369c6d49195234259cc1b198f128ca4d6c9924e33996e30bc58c932d21363cdcc56899513122634aa8898710865b2c666977331ca482c5d08b2f220647dcaae94c128ee45a46cb8fb72a4e35145d98c051a3a64e47198d09240a50f4b398f9928562fb47214e33980a2c64c408f451a4a59cc7cc933f214a58acc5b8d311a66585ca958e32a6ff45a4c9c922529aa34249aa920526fd3b7e1cf898f045a4f9c9c498992892042476f58e5932265f4b6599c731c947de4ca968b220657f41fc8989073e097c6178b19265a426c7db8f37315a32dca93898d2aa2261c6a2898f045a2cbc0d48bb317423a1c47f8c0510ae254473991ed1322333490597731b2e3b446c398a52e8e47dc4c49551130e440c4c7898d132a5a2c8f689912bfa3b44c528d871b2e32dc6178b19265a426c79b98ad199a5dccbf7920b1ce6254442b83f9073e097c7db95271a8a2cbcb9981a917662e8474388ff180a624c3a9902b1f6234248689675084e0f5c1e68e8d3336506c5f6948506264d24721947729aa62dcc838f451e326742b3ad747131a263c11681a927ce5e4c9c495e128663a347b7889700f665ecb3a51f7919e16accd983d7079a3a34c798bed290a57b47a58e4328ee46a4ca998b722d247dcc4e94d51e8a4c4c6848fb11ef21c7c953889700fa6602989cd872ce65d9c5d9981333a2519c6d49313319e4dccc3e8e7133c966ce4c797ef073e097c116973303524f9c9c3971b2f3e41a4201840529d666ca768ce7311fe665c98586332dce52e47688875347557f6afe8cb7185e2c64996909b1e6e62b44ca898d2aa2265c42196cb199a5dcc4c8920b227a36147db95271a8a2cbc5d98ba11d0e30145f694851c8651dcc5b9169313a347479654c197662c64743909b180a62ccd2294c1263968766cb8d451a3a4432796cf452ce664e469294d5335e3cb2afec995132e210ca1288ff12a2665c98586332dce52e4afe871f1da221acac35551aa7a554276fc57534c63942a6ecf3529ba441a76dcedb1dbe51548799a45343940dec499027206e49caaa8ccb7185e2c64996909b1e6e62b44c489952d165544cb39023199a5dcc7db952717662e847438c051a3a67a4a3b98b317da5022cf4d1032fc6642c684920b21a25a2c6cb8d45180a30bcc40980d1e8a59cc7cc933f33d23494b158bed317d659e4ca88ff132e659ca8e87431fba40dcc734ec1a1c665a49718d311a66585c7609a44b2cf26244ca990b1a125f8c9058cb7185e2c64996909b1e6e62b44cb88432d963334bb990d11f6e549c89e8d851a8a55445d98ba11d0e30148818bed281262cca3b9881301a3d14a6a96732b424d7485998172d664b1cc0998b7317e58ac68e8d24aa73210caae9777232623fca9c916734561deccb359e9b21634246a2902333d24cfa811d90b2fc6408cac896cb220e217442194dc9c673b04c7056cba84a496c2d08e78a06f1684ae95551932a5f8c414968b131223fc881898f10ae607cc8f879726ce39ccad195512fde5a44af998931eee15bc2d0930b0c5e40dc81096cb132e5524754902b04be38caaa8c99510521e5cad18e7326ce647c4a8981f10ae263c4c6968b0352262447f8e6d2d2257ccc4985a1261618bc81b96cb132e5544aa491df07ae3c5c82f905ca27359cc6928f992f7b58ac99fd33f2f7950ae6a2933f2c563494c40989d1a1262dc981874d285539b64c385231cd94d6eb1598e11a4a62dcc4e4f69a376641abdecd8726495ad6b6f9309229165664c9899732b25ad294ec99710865ebab0dc93310ae597431786332c3558deb1b8f709d3f365c9b95103932623fc881858f132a3a7cb1f95e929724a747a34e9f932a264c4c78e9f21d62644905910320f632dc6668d45342e361c3c196531026481435e858f2f7a341c6178b19265a26346028f6910ae58ccbcf88bf26b6264c40992d7223e3dd4b45979f117e624c9f797a50972588c3c196331042209c984885d130e08b48758991132e594c35e858f11fe0e7c2dd85b5288a44e449d94e71efe15a485888b1253e4b4c32382cb2052602c3e29a56a163261c4c984b927d644ac79790b10bf6589c8db54e79326204cbcf989327de5e941cf94450b6a261cbf786bd097260ccb11822d13d61e0c81e900d2586043408493dd1ed6539cc058f6f00f65d6cb13960122660a942fc92bf0796660289cc993102621649f785bb132e0e7c35e84b93066588c3c189872b2e3f5c89c903f29ce1c347bf8f6f230a4d84bad86850a814d6ec9194971e6e3edc49d98ad26865c24bb9926b21a21954b9a8bed18325354a048d1d2e9a5c027b4d7bd132a264c875910320f6685c6c396530b1e487c59788ff185e2c64b5e9425242a1d4c7d88f69132a264c88188ff0b1e235c35e85bf30613da65cf99231a0e264c90288130f063514666899124162c649968fb7268632dc79b98ad2ee64344b9a94d5097255a48a4882727d63da49ad9001348a51dcc4098872ce64c94b158d1d1a493a7e4c989950f06204cb4591030d7a163cbde89870972263c74f91c103522634b1f895d2bd2616cafb94b91e8e3d047bc885928fe5a848e692fd1ee25fbc7744e9f932626548818e9f2bd264547a34e9f9a8a440c4ca9a171b0e264c3c188132d16481435e921f2f7a) (q (ReplayFast.packedGroup 6 0x5d9cc3b9359311e588a83fc85711fe68cc73996bd11ce237c83f59af932e361489e95a11ceb5d9cb11d35d33a75accc0b90b2abfb57f44ca907b33a5598675f95d334a6440272cc721310650c678e9430b3a7674c88195fd132a685c4cb825f2d160fe46c3858f243e23fc58c909b176630bc72c8987165e598442d8d1d1a8a6394b118e75312627e4b94991b2f3e0a3c409816b1a122e7ccd795bd338e4eb273ad623220657f44ca9a17132e598468e968b33a6217472c8b2f130e097c1fc858f243e23fc58c909b1766445c73a8c2f16324cb484d8f37315a32dcafe921f17662e7c7439a45323a2654d0b99d32cc263949058d451a3a216c72c8b2f130e3edca938d870d7a1d343aa8ccd335e574ca3b8d092ca658cccbf8827342a365c9bf4e75b31e646cbcf9147347e204c73a95912a55588e4ca898f22062634b4595fd342e265cce9966110ba63949058d451a3a216c1fc98151cb22cbc4c38c2f16324cb484d8fb71e6e62b465b95271b0e1af490f8bb3062e0c4c79a8edb2f3e4c244138821104a624ca5c8ccd1eea12b472b97732c465e947c18987045a265c12f83f9073e62949538e8d2b5a4e5cb34901a9f072e7c74399af348a3424a3b96531f06365c9bf5669854a589ab30ce59130e2cbcce991032bfa2654d0b899704be5a2c35e858f243e23fc58c909b1766235c4679a0124b6624cb3089951e6a39644c3898f22065a2cafe858f24b626446a28cb7185e2c64996909b1e6e62b46669773241623fc467989311ae239cd0b89973402674c7db952704be361c35e921f17662634b349309104e2084a518b9f1d0e6914a3b9935196e57f42c7899524b6333458c909b185e487c5d9898f22062634d0b99d31cb223fc46b88cf132e68044c88f352cd24c24a518b9f1d0e6914a3b88271a8a4cb479b98ad2ee6482c4738fb72a4e361c2569623342a34746cb937eb26b52e47bb854f233e3474c9a833b1b2e58f472a937eb26b0c4c18b89912416265c1fc8d87131a60547c18d9726fd59868a396611a3a60c4a95c98f1a8a263411681a91b0e265c6178d09335e2e7c88b816d02be3c5c83859af9322482c65b8b19265a3cdcc568ccd2ee63edca9390d1327253546028e87348a51dcc408f451a4a59cc992962b335e54acc9a59f1b44e6192a51d893130e08b44cb825f2d160fe435e858f11fe5fbc81585bf0b6e629472b8501294652e47cf856f1c7639442fc994f226667c2b34c9951e6a440cafe858f24b626446a28cb7185e2c64996909b1e6e62b46669773241623fc4679893342e265cd0099d31f6e549c12f8d870d7a487c5d9901d1db634242a78d972cd2263c4ca968b22062ecc58c909b2bfa487cd0b8cb733a639642c7925b062e568c76d898713224074684898d132e492421388ff0ade39446cb8ebf1e6a351466688cf3126680446b8c2f265a3edc79b98ad2a4e097c1fc86bd21ca5fbc81585bf0b6e1404a5185f91a3a3e7c8998eeb1c7656648d0994f27123af4cf6835d30dd49266cb8c2f16324cb479b98ad199a5dcc4c8920b21a23ddc75f8987131e35145978fb72a4e265c1fc898d0352361c602924934a65dac68e833b2202100c20299392f261ef4a6a8b9f1a663a1cd228f30acd32e7c8cf8e87348a51dc91291a121e60b24b348f0c9cb3674cafe89952d161af42c788ff1632426c5d99103185e20a4bf1923b2416396442d8d1d1a8a642c89398932b665fea893cd0910b63b6c42e8b19265a3edc79b98ad196e549cd0b899704be0fe46c3858f243e445c5cf8e87348a5c04cc7960521b939664ca97e32416674c6178b19265a426c7db8f37315a32dca9391032bfa685c4cb825f131a361c35e858f11fe301446b88cf242a680492d9893199a5dcc72c88e710521af42c788ff1e6a4d349f0856f224e39442d98f0b116a528ccb1948c9cb30a64b308e5923326324c1891a11a1235146cb922528ee5d345f69408ae0322fc3a68ccd2ee64344c9c94d5306e48b4b805117932e0e7c9c5816b23b1674e88195fd132a685c4cb825f2d160fe44c7898d03521af42c788ff10ae4334ce989510f2e39cc46788d7242a6804a5c899131261d4c4739367095a18cccfc8fb1130e5fa44949075045a24ac88b93092e12209c823912b1e5e60e48885117ab460a6488b83dd07a268fc8ec92792f6a5d4288bd0dd1d520f3ca61901aa0ff1d4cc4986bd219a41fcb7394b9095a5fa42948527222e505c8654e339e6a4e628fbc8ff1086494aafed507132a5a2c88195fd07f226241cf825f131a263c8fb98e51c66217442d9815285668b4c6d8a531db538ce4ca968b131257f41cf910307f2097c7199747131e2634aa8898723ee6394bf7822d11fe509476f8427285640acc6d989304f641a4467963d00fa168472995d31f213b6e79a934ca85732dc6178989174255444c38b2f2856440c4ca968b2bfa426466694771c66361c4c791f731ca365c9058d452e663b6c68e8d09240a4d6a76dd103132a2624aa8898731ca47dcafe8d1d196e30bc58c932d21363cdcc5697731c66361c6cb920b1f6e549c6a28b2f17662e8474390d11db63b04a6094d528ee4894c40988f1e8a3494b0b94e4a13363941cf874d104a5b2cce3885b10b2447c7ce934d21323cd4bab542b97662c64743909b348a5154a60535b96324cb484d8fb71e6e) (ReplayFast.packedGroup 6 0x50f49509953039a4182c57c98f026636144c6968b0352301461798af17da5024ba6972525425cd4a6a99af2ce63474a1e56ef97da47ba87bc9971086265487b96cb199943de65b8c2f16324cb45d090091e6e62b44c3990b1a1257f44c494732ef66914c8e8fb72a4e466c4cb913d1b0a3514727920b28ee365c912519b932a265cccb86330c5e466ab1dc98f131a2654b4581a92bfa440cb1d90f72dde05140a497b93366496c66659b3985e2c64996898d131e57f411589952d1606a4b1d93ff173e40247db8cb71e6e62b4a9399b32a5643dc0a2910302924084bb584050806626497a8d1d1b2e097c727920b180a61b4027807d344e35145f694092c9a685c7a4564d9b0e390473a901b1a121e0cc85964d21e25b7c74b9309064e458c14c989324e53906720978f311e3e0ac36cc2f16324cb44c6898f2bfa08ac4ca968b035258ec9ff8b9f20123cdcc568cb72ee63edca9399b32a5634746cb8f491c9e482c6028987165a5deca7e986d2e4651dc8b499393232361c6a2990b29aa342495c5919b42e3d22b1dc98d2206263ccd9952b2c76029c0529919246256446665231a462685c7a452319b0e30bc58c932d131a2654b45952b2bfa440ccd9898f2c760294053989931aa2e7c8048fb7196e3cdcc569527180a4e245f6940903523eacc8c8ebf3296393c918804f1a8a34746cb825f1e921af4905822b1cea3424409990b2ca660c4cbf97e522922cbcbd29309104e589cd0a901b221a0a3cbba8399073a63c48004e75aee6361c868993929aa4ae4ba68c1718325c94c21868f32a65b44a1e93552ce639d295ccd8725c64434a3b8da71b52620445d83671e8a3494ca992b8ac7730bc58c932d130e53f45968fbf1f6e32dc79b98ad2a4e440ccd9952b131e26344ca968b0352642c68488291a8a0fe468e8d971e92393c90595fd180a58ec12f898f035204ccb99971b29f205bc0b697d11e6a568cbcf8ebf31265b0cbb5563b973e5dec98e8ec12e464b8cb1d8ccd28ee62047a296731f3241fcd0b8d86a0ff4b8ca3b910d3102369c6d48f451a4a22ec1b3967332a65ef2b1dc74d2c755b0e86995acaa573d24d0b8996afa35f44a9559b39e92215ccd989950ea61d54b7399971f62624cafe898f2d162634b6190f70292440c0a2902103524bd4727907f2462013cb3783f91e92452c3cb895110ae1af411593871c9e263c88189952d1641fc3cb956912a2215c3a987552dce24a44968fb1312657f44c696c321ee05240a290211e925bbc90a81a9303e59bc1fc914b0d7a08ac4149367296e568ca5c91e7220e153c82d85651f3e15d496f973900fa40e48be83cf0d0e437486588fb34795ce64c790f70292051481096ef07f206a4b9c9389286643748898ef322454e1e9c38f752dbe5ad403e8e3b29720c9c79a90f11f3e153c82d8e9725be15d4b86903922c60f3cccd5387931e43dc0a48145204206a497a83f904565ce49c4938728665104ac98e97279e441c757999ab36723fcb5e4eaf9d5e458a9e7c3170626568c86993cead873d2442b96c3132a3d24c0f898f220641fcb3780a7014a66cab61c8ff2d7966ce3aa87532dce665cb45938907f2452c3cb895110ae1af447f90cd0b1e6804a5c994f23b25a74aa4919f31d757b47a58f70a7cf204c96b95d11f6141fe4ca8f492206452c83f8986b03f59bc8818f492296393c4c7898d132a5a2c0d495fd045604ccb99971b29f24ffc0b7816d31aa607cbf793e720424e1c83490d3052959be7a49a17132d3d26727898f131a2654b4581a92bfa08ac8818c2f131204ccb99971b27fe3d24c6a966f131a2654b4589892bfa3d24c6a839f2206097c4c7822b03524ffca7c81332e365ccc727981f2fde4f9cc75902127124e1c8348f793366434c14a875502ce5b9cccb91d8acdf365cb3797ef27ce6262b37c98d07f234746a2898931aa0e7c12f8b19265a2e848048fb7196e3cdcc56952728e6482c4c3977b3216691494c83131e6a4bac75f976b2cde4ba4201840521a60cecb6189a3221263447b583a91cc639849459599068e0d146c39383221a5f24b9b8cccb03f26543cb839f2d16440c4c3882926ce607cad196912dc657ccc49862f1e2e4e2cccb816723b13d267a48b2f130e393c8249a53199a265c89e8d85185e2c649968ba120123edc65b8f37315a549c5f6920b23de68727a4c98f220657f44ca968b1c9e26244c6904934a6365c6178b19265a2e848048f37315a32dc6669773132e44f46c28fb72a4e30145f6940902665c6cb99920b10523d249188d4522624944684947721a25d34b9292a12e6a5354cd796731a3a50f27a4c995105257f472789892092694c6cb8c2f16324cb45d090091e6e62b465b8ccd2ee6265c89e8d851f6e549ca39920b2ef66914a3b9251a2d235148988d0924a1694e4cb8995332e18bc319919ba97225444218e7322f65794bc1871f10d6561a950d7ed2542654cb6189a30232466a824c995132e210cb6554ad90ba52b488f563b91fa5644b3796bc9c9f63944ca529987f24a6472790212c76626294ccf17273263da8afd15f13221c84412874d11fa3cd494c93e11d7e1e648249a531e3a3d229cbc58f233260dcb6b8298af8b265c78d97c49f075d34886552ba9f205b40b78290ad8b5b14c47507fb4665b5c83f525391fe494ccc18d873126))) (q (ReplayFast.packedGroup 6 0x440cafe89952d16393cb1d90f7213239cc41490a5244a642c684920b199a32dc6178b19265a5efcc918f37315a5dcc8688fb72686685c6c3858f0d7a097c6a2898d1a3a64e4a6a96c512be0f24cbd965910b64d3476d9107324e624c45f94b90ff64e5c7e584c922464152b2cda170b1e23fc1fc825f2d7a6804c499a3f2f463cd4b2c95ed1e96459cadb56c5b21634744149a171b0e163c47f83f904be35142108427131a06a483793d710ba660cd189a01242a624c47396c526aa4d7485998172d665d9cb39943d1a6234cc3f887e92ec24974bef94a1058e693aa10cc051efa610cbde8bed284251dac93c82924e656ccae9597b8b1e23fc35e968b07f2097c0d48f7d00f63aa4cbd8edb261a216c2a7948d3402467cbd195ed1ee15efe4ca963b131e5a2c8529225199a642c6849a171b0e23fc73990990d7a440c87b83f904be3514727920b196e57f4602898d185e2c64996839f2fde6294bdf8d9717da68c4b5e988d26a616fcc498d1d200e40accd59343324e62b4bb990d132725354929895f079263cc86e95ed1e963cd4af7525391fe5af4c49902b07f226340d4906f27ae4bc4929807d2ce63a14c954e73ac762654b4583cd07ae0f643cb88572132429488190f707f2097c4c7898d035257f411588ff219a163cd0b8e732d7a52e4d0087530c6667e4bd18fb12d3a46349eb956ea13342646c38cb71c9e482c4c789952d1658ec4c38c2f16324cb459694fd1f7e3cdcc568c0526ce2e7c98e90a5131a5decb91991d220657f411581a921ee466c7db9527321620a46a28e6d2332671cb65968f223d466666694771b2e5ef2912d9c72d1e447cce057bd9a123474bde5099b42e42929b3d103132a5a2c727963b21ee42944c393672f7e361c4c7898d2bfa08ac0d4919b1b2e0e7c6178b19265a2cb4a7e8fbf1f6e32dc79b98ad2a4e642c68488290d7a097c6a2920b11fe39b484c8ccd2ee65af491288ff21ee0e7c58c8b2d130e53f47df90a50d7a393c4c68c05220630bcb5e9893205666acba68bed28114896c499477244a43cc2929199349d5efe1cf882904be217442d91d91db605acbdf9116af7b4344c9c94d5310248947a28d252f7a5b429b3da172149466ec8588290d7a5a2c1fc825f10ae25443cb83d9079a466c9b396912dc6568cb6b839f0ea652e48839a3d23aa5b9ca559065289a448c44a99129ebf365c68e8f5ea14b263c8818e4f132a5a2c4c490f7214a586c6cb8c2f16324cb45d090091f6e32dc79b98ad2a4e57f4b1d8d450842109c9058c0521323334bb996ef1a124814c858b2f1a3a4d1c8f7898f2206263472789952d16262487b90a52c365bbc684878304be439c47f95fd31aa5fbc810804f1086654c7e396331eea63d498492f124c2257c78d889710de177ccc451ef9b0e53545f691ef28ee45a49bf99d31b4e4654942989d2102610cbd359d39e8a3494b39933f2ece58ac9ac961726ba4a14ce95953908623fc2b795f510de3942b77d6ef185e2c649968ba120123cdcc568cb722062654b1d90f713125a2c84c8ccd2ee6586c8528fb72a4e393cafe8d1d1b0e482c868898f131a26246cb839f1a8a10842138c05185e64e4a6a8f5f28ee40dc942935526ba42ccc0b96b32ece59cca1e99531efe4e72ca9cc2f32a65c949dc5037980a610cba68bed28113d7e90590d132725354c4092251e8a349494297bdace6585cbde56ef985e2c649968ba120123cdcc568cb722062654b1d90f71312263cb459099199a5dcc727920b21a22634852961b1b2e3edca93839f2bfa351421084271086557468e9939273a50f4b398f99267e58ac692988128ee5bbc88189951c9e43dc852961b108650944c48b19174240244c6839f180a30bc4148f5f17da5024ba69037205666aab77cb2f2ddd40de47f9036a73b26240999953273a4a82b0dd0f7132a5a2c4c7963b0842393c2138989214a57f44c681a92206097c1fc98d52fde40841e6839f2336586c9eb928507ae3b445f68d45185e2c649968ba120123cdcc568cb723da3334bb9920b1a1243447db95271a3a64e46c394d51d1a63cc597885711fe47bcaf68d9728ee654cc40943d1a4a59ccb159a5ca7af263403d997b27ad3b464ca8ed121ed42968528d8722062654b45963b130e262487b8e4f04be0fe41cf919b1b2e32dc6178b19265a2e848048f37315a642c68495fd28e65decd2292e3323a20a47db95271a8a482c7369099199a51dcc40980d244a3d14a6a96d12ce6585c99f962b1a3a3492852c99510864294b658ccca14b440c4ca968b2c76261c4c490f71c9e097c1fc839f2336365c65b8c2f16324cb45d090091e6e62b4c858d092bfa51ccbbd9a4525c664747db95271a8a482c6029477310260347a296731f324cfc852984d1a3a3494b158bed317d466ec8588292d161e5c1ec83d72d225b8cad198930ea65b9cccb999aa1ef265cd0b89971086265487b96cb199943de727899721ee365c6178b19265a2e848048fb7196e3cdcc569527233644f46c28d4524165dccc578d0932162cbc68e937f2dde51dac57cc2f16324cb45d090091e6e62b465b97731c9e482c86890f71f6e549cafe898928e6466c4cb913d1b0a263c4ca968b2c763514210842722064894a3b9a45315e2c64099899710863614905898d035208acbbf955d1a3a64e4a6a99af2ce6) (q (ReplayFast.packedGroup 6 0x393c4ca94890ae623fcb4595e912ba48248818c2f16324cb45f693531a3a5df442e885b1086215c42c911f2972265c6c38f9d2e3a097c1fc920b1a8a4edcd30951513122e7cc9186bd2b7a56cc2309463266a333459799b52c9262b49a18d97304e46a47b894f109663c34ba68509102e619cd0a8cb728ee4dfabbece4f132a23fcaf4977d132a393caf4972b31f25aaabbed77d131258fc2c794b9119d54564ca8e4f2bd2447c42d968b131e440ca8a971d108652e442e98a5132e541cbcf881329b95df64ca8e4f0ae623fcaf499151ca23e74a8a898f2206393c4ca968b132e097c1cf982f13225fbcc5283f92e8e23fcaf488cf2a0e5df4c49954930ee47649af833b271261948e6989e9ffb3334886571d93222094b8e56ab90862574a1295e522f65e0c38f886b2d5554564ca8e4f130e133441495e912ba23fca5386df1cda5454c8a911f30963ff4ad456779086261c26688292bd22574b3b91cb341239b438f8fc92d55588ead092c72c45472e4c391cb08f645c2727d5071c9d43dec4796b29c9f365c4c789952d16393c87b9099244a347459790a5342e361c2c7921f1ce61af4881963b1a8a1084213920b196e30bc58c932d2ca23424b0a98a52b22648c6668fb726863afc58c932d32463cdcc5688ff180a2634b6b9a0132363f2cc789701225e5d345f694089d7f440cb0a8ebf131e2654b45963b2ad257f44c6822b0352393c2138421079630bc65b920b1a8a43dc12f90991ce64294d0b8d872ca256446668b19265a6294c918fb726863cdcc56977328425ac45cf83d5244a3474597858f11fe1af460291d92a925ef4c49918f2c0a4edc7da88270ba21804b848bed1d8a41047ff906eaf7b2654b45963b2c2a0f5488190f707f24294d0b825f1d1a30bc4c78cb71c9e482c6a290991ce6361cb289591199a2c6499698a532463edc9a18f37315a5dcca109a3f1e6a5ef2b65d893323541bea3b937eac2b5944b0a9225214a2654d0b858f11fe426435e968b220643dc1fc825f131e58ec21084271c9e26340d495fd045641bc42e833d06760f24cc196cb340258f4c498ccd226e5ac414c9a4f1e6a5ef474581192612559c93a96250752074cc374e8babfa2654b458e4f220643dc12f83f9214a4264d0b96512c2a41bc19d963b0792163c47f885d3402263c19e963d3306624c89b96cb199a26340d4822b269a15bc72897bd02320d9c93a8e8b26bd5ac64c6901b02325ac493a57bd996e30bc58c932d32463cdcc5697731c9e482c7db9343173e59449128b2f214a685c6c3858f243e39cc84c86bd220643dc6a2901b2b5a5e94cda8f0d23f65ef48009576a26f263c4c681a9254e44dc03e816d1d0a560a837d6512c2a263c4c689952d1606a487b91031ce657f47279099244a347459790a5342e361c2c788ff0d7a0fe412f8d45241632dc6028c2f16324cb4837895f20e62e7cc918f371f6e62b4a9398fb22062634afe89952d16393c87b90a52132685cb0a907307f2263c0d48e7320de100c4af8d09244a34745978d870b1e487c35e825f2c7635142108427241632dc61798930e9a63c4746999b291a406c79a91592b5a1c8cbd291011cae52e2a46c58f11fe3a348ec999b20363cd476d95ad10b615bcbd28fb3291a6682c7dd6bd276e5e7cc8d972910b63cd4bd18e8d2a92441c80d919f2a6a2fb41478fb531f653c47e196f10ba21764c3d98272b726474ad895d32bae42348dd937eb1e32c6499699231f6e3cdcc569527173e23fcb6b839934023f2cc788e992e0141ce1fc825f131e06a41cf98d51d1a476480d816902d641cc14a827b2c7958566178b19265a489459796151f7e3edc65b8f37315a549c4ca968b21ee3aa479a963b2bfa263c4c681a92206097c1fc909927ae0f244af8e4f009e39a49848e731a124294d0b8d871a8a1084213979f32f61d3481b8ccd323a51dc7af5651a14a265484c90f7131e5a2c72795fd2206204cb28951f132a5a2c4c790f71ce6440c1fc898d03524bc44ca968b131e393c8528783102657f487b9225131a0cf419d96b933094bc6837898d132a5a2c201963b131e43ac6668cb7185e2c6499692f132463cdcc5697731c9e482c7db9343173e4294b298783102657f487b9099244a34745979a171b0e487c73986bd2206097c6a28421084e4074cbf979f104e624cd0a937f28ee69148008b4131e203dc1cc93cf2c3d547e16982d52a3e0b7c027825f27de5e7cbd29893052e570480d994b20415b46b6898610fc649f4b185985a7de5ad4cc2565197da5942978c9950f064294d0b8e7321325a2c88190f707f2097cb1d8e4f2bfa26344c7839f2fde62945f6965125e20f2474691d9203605ac72f828ea5e30fe44c781a920de4bc442e9983014a38ecd189893226e0bc40b69146aca326548758ccd196e30bc84c90a5243e48945978b19265a4d4cb2898ad2ee6393c905988d200e4d0c40984b91a3a685c6c38e730d7a35146028f7d2c2a610c7df94092e9a51dc9bf983321e548966cb89952d1658ecc858d091c9e482c8529225199a32dc6178b19265a5efcc918f37315a5dcc8688fb7268620a4d0b8d870b1e23fc73986bd220643dc12f8d452d8a0f5475f96051a3a568cc499939272e5354a109a3f2dae68047e5922d287a59ccbb3935926ba42ccc0b96b31b522224c5056c5931e) (ReplayFast.packedGroup 6 0x6c481d88ff23820cccc049305131612e47278997071a15cc12a929530024fe433f98ccb31b0cfc1a083812df142164c79667210a66348e98ee52d515ffea6797ff22e1531e6028bed165e531c58c909b28122e844c48bb31316396c8fe95d49eab5654bf853319e664cc2a89d0531e6544768df98169c9f393c4c552e7a5ce4472c72c8130f064522836cf1520d93e5680d8f94afff23fcbff5327a87a3d149029326a67f59cc99f52f7904e4bda727ce4f326263944ca968b2a26265c7aa89891c9e3d043138629288a0fe412f94b90b321abc47f90a92e521184adc95490bb24b62c72ce4f132a5a2ca8989971eaa26247a0862b0c4e18a4c729445324e2cbc4c394b9234a34242cc998f2dae0fe412f920b16324cb45cf90091e6e64fcd268cb7267a1abc5d9921f330642a4d308e8722363a3423095bd2a4e3474baf8ccd245a47eccb48ff91b2e44e2c93d4b9324d3d067278f5513123d0442d98509e832654b459513132e3d041fc825f1c9e3d544c485990d5e1a94ae887992ba652e4add55d1aba2261c7278f551312166435789950d4a5494c72901d0bda013cc0189951c9e3d544c485990d5e549435295d1130e2634c72901d009e4c8440c8f35349a55a4b459513132e3d04c96989329723dd4256929b2d3a41d4925910504be26242cc86af2a4a642436c85d50bce59ac47f97a5341a5d7ca37853b2b9d59aeb359147052e3e3c15095492cc6051408d8e38a6435e7c9a694b926124c82c01d2732b724c24925921721514076c72920b16324cb47aa8b9f20123cdcc9f89951c9e2624d268cb7267a582c66693432ba22cbc4c3901d1a125a2ca8989971e820fe412f85990d5e1a94a928d451b0e2ecc47f921f32121b64743911b2ee64344c0188192692265472795131eaa2624c7289971e82097cb4583f92ba2600c40c8f350b321abc35286d932122ecc9058b19265a2e7c8048f37327e693465b933d2c1633349a1956923a65494a5c87f9095a4a6cb4e90752c625fa4275853b2ebe51bc7b8894d0e321fac3ec57e9b1262c649968f55173e402479b8e871312487c88d95d1165e40746849513132e3d0412f8e4f132a1664c72920b1a8a693465b8d870d5e2d0cd0697e91ff2451cc389a331f963474b805349b31e49cc46795bb3306646c46f930910ae447c74695751a3a12b494d9349287a492ca6a967322664c948ce962b23f634947fc9900b00723fc4c385990d5e1a948e99525325a5a2c4c69803132e5e7c9a694b926123dd4256929b2d3a1414c19907524964864899804b01ee03e48ce93891ee23e04b418e8d1d0a0e641ce97f8aba3393c357950ca03b2654b459513132e3d041fc825f1c9e3d544c485990d5e1a94a92992d131a6394c01958110261e0ccbf9579203a642cbf8846908c2574498498ed10b66142c76c9870f06474c2cc898d132e52e4c768f752d3a41d49259731243244cc47f804b01ee03e48ce93891ee260547c096831d1a3a1420191629e83393c7aa89890b321abc4ca86a52a4a64b4c72899309725604409878332fe4074c85965308d21184ae895691e5e4c24413898727d623d490a88df10b6447cc76969d20ea492cb989133233a18147a098111ee1511672789951326560423090a89eab393c2d28e4f31ca3d5431386292a26265c1cf89952d16393ca5c979f1026264c1fc825f2e8e23fc85493a11ee640849524f559eaa26329ccc99327324084a225321895a492c94d54459326097ca2298689eab393c35789952a4a64b4c7295072d16600ca898997073e23fca9089872fde3d5412f98a52642216c9e2856f2bf65524c4991d926be40accf85321aa26639472789952a42261cc96968b1eaa62944cb83f904be5fbc47f86af0d4a474ca929507073e552c9528e8d312652e49908f75095a666c95397e91db6578498496829eab63947278995325a54844c397ef0d5e1a9436386d911fe474ca9295072a26265c1cf968b132612e4409878330665e7cab4989326423dfc086903f201a613c42e954b1eaa484ac72d8e51329552e9d0954b27115116754901aaa27210c72789952a26189c31494b923c54c861cf86af0972204ccbf9321203e5114b415513aa26210c72789950d5e478c85f995b297221dc43984ad0cb5485e25687992535544ea898e4f0d5e265493288432d1623fc2d291e3217e485c8fb993134d24604c8b9871284a624caca87532972574c4c4898d130e2644bb4902b035212b494d86a520ea55a436c86c72be23d8c86793331db654ecac399df0f8e46b498655139c9e265435789932a2612e4ac088130f0665fc4a18ef1257a4a7446e8e4f0d5e265493288430b4a5094cc997690d4946b68d69336b3e34e24cf88e50ab2f264cacb8a4d305564864c385af11fe1b5c23d9921247d60ae4c989971286210cc1584b90d5e488cc1993e129be461c8b385292f5e4eac794943b2a2d565e4cb88433056264c25c86af244660cc9f094df22ae14a4bd787e12a2d40564c987df202964fe5f6988c9d8b3b14c9f51879326250c8c35a639086698a94ec993132e4a744a19596ae2b5c54b414f559eaa15bc7285a639326250cbfa903ea54b5e7ca8388131e6a4a9289ccd452f3e541c4098cb71a1251dc71b9881287a44e299fcf99267d51261cf81092892698cc6e5663a71241a481096629c9f))))) (q (q (q (ReplayFast.packedGroup 6 0x66acc0698812bae3d14c26935126de4d547f7976723722e842c788e52d5d46e64cb8bb3241644f46c291d71a122fb44c58b192372519c6d691bf21fe42ccc0b930b29725a42a0bc98d282e08b439089971d3e06a4c4199ad132a4024ade856f2ba6563c8c6890b1316393cb6986bd0b1e239442196af31ad505e4ca89971d3e26340d4988313164994a0b5009932a20943908d971d3e26340d49883180a393c72c827d132e2c649968bed26a6262c4c48ba1072a04fcb9996ad201223f49f9838510861d3478e9a2b1766518c45083ab056e66448d48e87115a3b1cd20987d1ce2446c8f68d4521b6347420189a32fda0c4ca298997227a361458c932d17da4d4c8049463311a4cec5d98e873112502472d968723ae3424cb494d526aa1c8423c98b91dee32dc77d92e3287a59ccbb395ab2166605c8e28dad28ce58ac6928f692bae4c646179741165d514ea2987990f2a574c7ce93c7336d505e3a68825130e39b4a0b95389cb3265c72c898d25222642932c6c124c939667278e590702265472797931cb20d0419f8991132e5444b1696f8aa2326443909511130d5e4e4c4898b03522654727997d132239641a0833f132e5c7424089872f2642fcae9960ab1af2094390898b31ae22844559453255e3dc43cd84b3337e461272cc1a9132a265c4c8874d108623f474f9883104a1c84b8e8e592202574a8ebc98b1c9e475c215968b1329475e4c591d72d1626528ebc8ff1c9e475c09f99bb1d3e262c4c496d30d7a467c0aa815320424aec19983f93492097c1c692291c9e475c09f99bb1d3e262c4c496d30d7a467c4ca92d702aa054c81092bb06660fe4d2484b92ede6494b8896bb2ae2413c8c28f6d2f565fdc38f8f711e124f52914c98d1e425d8c8ec9229260a435a8ebce4f25763a7c8eb989304fa55f44c852bb9c9e4aec13e8e9f1316393cced813f1312265496b899713123c844c68e4f3376262c4a184b90702578c421995506ea67749ee96cea5774aec4cb8e4f33b604fc4c48f21131a08b44c584b90d7a46bc8e089431d3e5b4c8c299bb233e26543c189910e4220944859381207a45848518fd331063c24c3f56cfad9e60f2cedc98b132e250c95d8995102612e474f8e4f33b653a435e96d31e4246144c6995932fe3c4486059db9c9e624c13e957d132153a64c4899729d24aecbf78e9f1c9e0e544c589950f06204c25c99db1c9e06cc0d891cd22b64a0c1299678b3b75824ced89951c9e0e544c592bb102612e474f9959131a427419f83412c7a6814c19509d9c9e42741c259dbb3b6210c4a187831c9e59e4a3e93dd207a5d12cedc385067e0d048ad963d1eea676c7cb94b92fe1676eced99c9131a5ff447f8573210953a64ca94e9132165660d498331e8f59943579666a577642c4c351d79c9e097c8eb4e9f9d3e262cb4589949d3f3a7c4c589930972393c21592bb02963d1c4c6895d32b2593c8e38573132e250c79089892d5a210cce4965b0d5e18749075959932a2644a7489929e8f3a7c95d8e4f029610ac4c5899309723d1cb2791c732b2264c8e38e4f029610acb279a552d5a67248ad8e67132a565c3c196b4b2b3262435e89950f0660cccac4f47932626444ca882531c94aee4c9898b257626244ca8f4713164aecb8a8e4f13121af42c789931d3e39248e389950f0660ec4cb8333085640948b59a49127624cc1c68d8732162cbcb298d4516324cb45f693532136518cc46921f17662e7c7438f1528a24cec90584b9045a3b4c4c9898b132a594c6a28b191d0e1af48e3920b240a12e468394cd1c966394c19850527e24f9c66692d12e46209c89f8cb71c6e51dc68e9735310250f469294d52ce658acad092c72b5642ccc0b91c51b5a365ca334ed39da60df468e8d971efe40f480692c322c255249ee906b2df647ec98a8c2f2fe24bdc4619569307d3b4e4c9990b132a3b4c98498e4a04b262c4c48993132a594c3c1858f0d7a23fc25c8e4f1fd24094a4b87e111be230c77492b5207e5a5c8238f2b1f994c5665b8ccd16323a1c4c992051a0e2fb44c597232d0e65a4a6a8e37287a51dc98a9673310262dcbb38d2526da4d5cb15937128ce4dcc995911d21653dfe4c4858f0d7a393c13e88ff1efe46747e591331186582c95a930925cd5c564ca89890b1e1af4c1b88df1dd13d1e4c695e9322a3d1a769ce4f0666264c13e8ed330124f7412d98332e2a141295dc9931d3e39248e38e4f04fa23fc215898b097204fcbf789950f064aec4c6895d322a64c4af494891f3a3d84d31898a9ec3265c7b098a927ba3f5c8e692c33266453c4a0893b0fba1f7cc2f91d327fe63943e098e2a577264c4ca87831c9e04fc8e3827d11fe10ac25c822d03526394d31899706663d84c5492bb27ba4b0cc99914f0f8a1f0488098e3326e5fc490b94b8b1c7393c4cb8333027e0e542158e6731c658f492285751cfa599494698331fe1698e4ca899331ca209c3c195690972250c421915734c663fc3f087c330665ba4ac35a6391fe264c25c9a629c93264c8758990a9f3599435794f89d3f261cc858992a6eb4dd499590b3302e3a7c8df58a9b152393a96bc81325ad3e364a78f8cb16362c4c408e492bad588642196212aa93b1e7638ecb1d925c6c73398c0a13b393c84e99292cf167267278341067e263c2159a5533914c164cb8e4f0366) (q (ReplayFast.packedGroup 6 0x3964b3b885d1c9e265cb758573067e0d04b1e8995131657a4b10895d2cb623fcc9b97f5112e1b4485e91b4ac432624727962133195bae4c58e59132e2654b3b885d130e20a44ae85732dd61b7c736981b2cb611dc2eb96f2a6f7665c317937a9cb326544c696771c9e0e040d48341067e217472c89971d3e262cce28e4f2cee265c42e955d11fe26544c6838106e206a41a0833f1cb209f474f898b2e6643249d5963d045a66347a397ef1eb667ac85f96c122b640847ba807d344e38eca5c8f9f2f3e3cd4a9d8f6f2986257c86996f533b23dc4d0685230a6a58c29d5c98d21923a7cb998e4f2cee265c42e955d11fe26541c081a90682396413e8987105239b49d58f711ca21c64b7a85750ade3c6c4a89179132e59dc42e96f5129a255c47f8e510aea26544c3882913161e64c8897d90a52149ca8b8f4324cd45e6a5c91791ee616a4a8e847b2d3e456c81099d922de0b1c16283f3250e62447329175214167164c486bd2da6239484997a5338a58f4cc6936b217e510c78f59c59c9e2624b6989970b1e671447296af11fe49944c388291cda4cb49d58a4312ae2534be290b90f3655a2864ce4f2cee265c42e955d11fe26541c0898b24ca06a476e90c9132a59dc727838106e206a41a0833f10ba396413e89971d3e262cb1e822d331a3d1cbf785a5217e456c8109a611eea01f471d95d31eda6754a5c96311f3e1c7c96a853b33ed43264c398211052459c8e986d70dd21b3cc8890c9248a5994a0b93db27c645243df8f84a82f3944c48856f0bba1c7cd308f6cacef265cb3b89951316505c8b8c8ff291215cc93288432bd22574c8a99df2cb645c47ce88a522866984ae294110966131496d92c50d9642d2b3bce4f282e3964b3b8573035226544c595e912ba09f44cb8e9f10864d1493290db3262522447f991533be45c47ce91432cbe698409f97332e3657147a390d309665edcbbc56ad91565b92b3bc995282e265c4c592652ced505e7278e59132e3a7c4c5898d0352620ca0b814b2d5a2624b69988d009e393cb568989075e09f447f97050b1e3df4ce286070ba26844b8c81191f29623674f898b1c9e3964a0b96ad132e26340d489953106261c414932d9cda5c12a0bd417199a3a7c4c681a93106301458c932d17da62349a9909b28c65024a3e9611202e4cec9688d4523ae342472c920b17da301458c909b28124cb49a994632c22405c4cb898b284632dcbb990d113121af46cb8e4f04fa265489e8d851d3e210c47f96f511ca163cb8296af1a3a5a8c25995b132d250f48d88e5b29aa59cca3b9822ae0b210cb7a9704a8fb2fb46028b1921365024996935328c6505c6668d971d3e26340d498831c9e39649058995132e44f46c291d71a1262344c5813f11fe210cb7a947d235244d46a28f4726c6163c47296af1a3a48b47b895b11e2612ccbd4882926764b445979969263e535472d93551c6e50f4b399767236256ac8599817238a36b4a33962b1a4a6204a3b9607196d4d8e74f8e59226a35144c6822d132e210ca3e81a931065bd48d48bed180a2c6484d9409265a4d4ca319417199a365c9058995227a36148eb8d09311a262c5d0936317662c645d08e871d3e396489a8d45131a06a4727813f04fa0e549f9838507563b1c4cb884328fa620cb7a91a9132a5ccc9968bed26a6426ca319417199a365c602920b227a36148eb8d09311a519488d933b25a249cc4148a53165e531c71b98672962436c68e840321c6268ca6a97ed26aa50f4b3997672b5642ccc0b91c51b5a519cb158d25310251dc9cf8cb6a4e7262c4c681a91c9e04fc7a38e592fde3a7c13e839527e60e141d58ec7132a5ccca0b9883132e49cc391871f2006436c20190d313460c9c83c9311334e0c4c7278799095a452440b986933b2683429d92a305b60ba497459a79eda3ddc85f99a72df149ce4c5898d0352393c09f8f471d3e396413e839527e60e141d58ec7132e2654b99988322024dec86d840321a6268c193927313460c4c727827d0f3212b48a487d9102e0c1ccec950f0a766832939d2730f2a574c7ce9a60a4e752e49395363a45a3dc4ad88f7d2f524cec9688f131052294c59794c71c6e619cb9a94d526aa4d8c727813f072a09f44cb8e9f1316524ca5892452aca2f14cfe8165203667629b1cd1d287a59ccbb395ab2166605c8e28dad28ce58ac692988128ee4e7c65b5607902e581a8d8c843131643348d88633346d3c4e4c589971d3e26340d498831cb2210cb7a8e4f027e09f41ca838528fa3dc42598f4727e60eac76389952e66400c86d840321a6268c1938f130f364ba4a8389a30626393c13e986933b20ba4d0685352a1d3c4e7279149102e67647899a0caef35de4cec54b19a8a2ecc727827d2416265c89e8d8523ae342474f8bed13162c644989493261652c461793630c66638465b94b9310a3da4c2692b3301a3d14c098f3529aa59cc9638ffb28ce54ec6d68e71237e43fc859932f1fd9669e81099a6a0074c2c9bdc9310f2e4deca5886332be544d672789971cb2210c09f827d072a51f474f898d0352620cb7a91a9132a2fb46028b1921365024996935328c6505c6668d97241644f46c291d71a1262344c58987165a44d44149167202e39b4c88933b25a2400c7b88f7b30424fec8e9905f0dae32dc72592452ee661ecb32914528ee) (ReplayFast.packedGroup 6 0x670c4c4813f1d664acc19f8341239e4744bf7944aa5674accce18eb31312266413e89932e6604fc01c831908562654ab581a92e36436c86994f72d8e265aa25da51130d55ae09f8215085655aca2589969d67670c4c489991d665e2484489869d673acc4cb8991132a504c4c64eb39322670c4c492b3132626644ca99b9120a209475959c3a566264cce1967d132e557c4ca59b99322242c4cc81a908560e34199825f21b6257c39099b8b387670ca7a827d131a4acc4c98999085626541c6825f0b1e5e6c2b988ff21ea23a4a2e976310863b844ae90ab2dea5f0abb1c98d08560ccc1c6858f11fe5174474857313260fe44ca97a312ba512cbb18fbb304e470ace1c99711da26644ca884333862634b5688ed085642ac77097c2a1eb264c4cc83f904be0ccc1c68319085605540a99021234e3aa487a91072cf654d44af8e8eb0c7618cba554f593324acc4c996d30b1e23a4a7a8999027e00e410a94570b1e26444c6842b132a4ebc9879667279206c40d9913308fe40ecadf8f792782590abedc09f08564c04bed948aa56726543c192b2a38723a48e185731fe25f0c44496e4a567265440792b2a03309f4199838d0856262409f9495070a095480c5495afde525299ccd0725c651dc6838993287a4ce4b90913aacfb26543a1899903520fe4a0797b3085659f43cd82d305aa4884a8d8987045a571a759d90f130e027c4c6842b218e3acc826544b842a515c47f990f130e027c4c6895d0ae60fe421594b3261e0e3c98090c721566454a4a91d3238206cc808825728965f9cc13994ea44326544149220ad8f2654b6385a10b524fb4ae9809f2b86261aaabc8ff29a1557e421955eadcf5b9caab53af932226344c393af2d4e20b431098b4a75f2644482898d130e1b7c9d784811dae38f4a644ed9807652eab9ed45717665cf28aac987105a4552a27d087289d42ae47182151086662cab5c98d28ae23fc4218573321e55ac4ae8987013e599c8089087238242aaaeed3f7185e5772863c215027e4c0484390c69dc326342628ee11db2643c2b9956b12ba46d44c396852bee027c98791c130965e2ca4c55ddae9a57749809834aec7643c4c3898d12ba15cc76c8ee12bee13148da91c12ec65a14b6e95c6ae7b30bcc568bed2e7948ee2c788ff24753a964cc81a906665dbc86d82d505a606ec752568dad1a4ca2808c5ab20213acec878987131a25742b984c52bee5a1475953759b0e4dd2a2ed45728ba688491d96fd210d470e8e18988a1771b2c85d544fa18e442a8cac987013e51e46d38da9232a623c1b2836306ce0114ac290f9064e0ca40db944f248d3eeea2b990f130e027c4c68ec31f76593ca354fbbb21e261c4c6867f098a57dc7dd9a1aac9f5f0ca2e9086b06b4fdc5d98989173e487c9949878af23265404f9791130d51d66d38da906ca22e4a3a5053a0a660d459756779c9e262cb3b842b2d162652b3bd67713165a2c4ca56779c9e59dc199964f071a393447f96610ae63a7c1fc9a4904be262c8eb89952bd245c4c8a99a32f5a4a547ce9549304e41ac74f967707f2393c4c5964f1c9a475cc878987132a59848b897ad2a9257a4c8a8f9d04be0cccc5297632eb24a92835c9890d7a590c835846131864c6ab27d661131626544c8971d2bd2447cc175661acc259dc74f898d1c9e06a40a5964f132247b4ac890d6acc326348ebd1d71d3e262c72789892da61af4b3b8333071a59842c7919f11fe26540d483f93492097c835909302aa054cbdc98f71cda262c4c486bd11ca5c1425991b09cdb668c94a98c331d5424e74f898b1c9e475c4c496d32cee0ccc1c696610b1e1af4835919f11fe26541fc9a4904be424c72796772cc20e3413e97d71d3e262c8eb89892da60ccc2c786bd20d623fc736899503520fe4d2499dd11ca5c14bd28f7d096656b48d882a92036435cae097e12041424ecd19295318663ac46488c12f3e424c79a8fe6b187393c13e8f7d0966406cc6156619d3e2654b309676b373264419983f921ae1e6ccdc91b2acc3393c0d4833307f25982736ce9f1316393c8eb89892da61af44c388ff0b1e467c91d8995105239b47b887192f2a3a7c72791d7131259dc0d4833307f2692494991012b0e52e4ad994aca3af3a7cb3b8e4f03520ccc1fc9a4923ae262c09f973b31aa593c4c8872111fa265475b9a551c9e593c4c88831071a23f439092cb292250d476794f931aa097ca9e94ad22be50c43cb9298b4ab261cd2a98f70f2e4efc8d9573b9d3e5ccc727813f035259dc19983f934920e34b9d999d04fa551447f97ef2fae0eac763914d314a40844219448a29b393c13e8333229a510486989a32a0e3ceaccece4f1d3e2654b3b81a906660fe4b30c99112161c84b8e9a4904be393c1c6874d2cc266e48d9573b835259dc8eb8e9f130e5ceccce8e4f2cee5cec4c383331d3e0fe4d24898b10865bd48b3992133a9459e4c38e4f2cee0ccc74f83f93492210c13e96f5027e23fcbfa9167035255141c697d707563b1cb99825f131626544148e6d1ee260849fd91d3248a5994d27937b1f5650e2ccec9951c9e6674c8f8743264566764148e4f07f20ccc12f999d334609f49cc8f35229252dcaec573b930e2644b9d9500acef262cb3b8e59132a45c44cb5677931659dc727833f06825bacb1e9621035250dcc988e58ac43))) (q (ReplayFast.packedGroup 6 0x4f7ac9dc035059264ea904c9992fb210ac90481a91d4a436c4cb81bb037e4a44ae3899102aa054c13e902126d2546c1299712a4134824a2b921f338632dca548999085630bc6a28bb31806643c4c38b2f013e544caee8bed2e4e62b4a93991d0b1e551490599f3132e3614421913d1e8a67cc79089969e8b34249718f45108623942c790df13293d166669477310260347a294d52ce656844ae9209133210ac61794571766365c76197672fb656ac5cf900f2652605cc44945b2bae498a87ad6af245967cece197d92a8a09f447f858f321e261c04f857306322664215838d04be0fe47a793a32c265e74cf98fe721ea5f64c8789990856261c04f99c32a8a09f41c6831904be5e749d194fb2fae435c16982d52a36602287ad0f5070a0eacc4b97d71d26697cc77953133455f5e1fc825f071a09f40d881b3239a4084b31971305460a9415099a32fae07bc9735545932a5c744c893c1223e60babecc999085626544c997d904fa55144c48215072a04fcabf83852a9223fcb3c93dd24aa262409f82152afe55244ca991520325e244c394a7299e447c7b68f9d255140664c4857312ba645409f82150856643c4c3809f2032599c80897db289e421c4cb91c11dba4ff292ac98d03525e244c3882924aa2624c81825523a149564cb894324aa230c7c95545aa8a265c47289931286163cd28898d2fb209f44cc89952bc64f74a7189950f065e24b8595a5130d5516ce18cb728ae487cd288c2f132a26644c997d9131a06a42158fab2a8a2e7c80590fd17665a34d228d071e665464602987928a24b8c13e88ff1a3a0e34ce5920b240a52a46a28d9726ea365c4cc94572fb223fcce19a51131a34744c989952ca6163c0d48c05243e1e0c9028d07196e52a42158c2f1a8a2ecc390874d20a626543c1842b2602204cbc85053973e5a348299a4530f23ccca8c94512a4e4b8ccb4943d2ce62fb4c4498c91f32575c7b48d252c5663149ac932b12862394a71532b9b0e34744cc81a9243e32dc2158c2f1a8a2654c4495d71ed23494b1594672656403cc0b945b1b4e36a41b39787130e027c11694f32dda03147c45375999a4d0ccb494773102621c69296731f3258acc62935926ea44f44a188432b565fd4807981728b64d2c9b8936d316e61245f69888b093575c60b8c191ce21a3c76e9846a6eb515c5d989932d1a481468399c3133210ac6178d451b0e4dd4a33937126564db480798b7302e516c5f69474aa8b0e342c781a904fa1e0c2158039027e5e24b8d95452fae571c4c383ab23a620a4c24923b2dc240d41499699058a534cd2458c9904a09f41c699cb13261e0cc64978f308639c48f48f890fbe4f7479a9307205e443abc3cda71b5222e445d88b72512163cc2484812f0e54a48c99760a9c7264c3c194e2b4a369444c989971286156c4729457132a594ca44858f0f0615cc47f8843217649bc45388a52086411c8a45a51b4a22664a2b97d911fe163cd238995132610ac7718987013e4c044c992051a8a34749058d07338632dc6669457243e26542c7899911fe3b8c59793f717da30bc5d98b9f2d1a41b4a3b98811a4a58ac7d29463315a5dcc868943d2ce652a49a199691f32261c2b9895d0856365cb4998c518064d64af5822d2cca4654ad5900f302e516ca338d870ab62394cef8f3d2d6d69464cc94572fb223fcce18cb72952482cd238ccd268648244c992051a0e10ac6a281a934a2300c5f68987165e027ca0093f72bba347480992e328ee65a4a1e98812ce63e64692962b2d2734749049457243e264c9028d07338626642158c2f1a8a26545d98d97318a4d64b49809f28ae15cc4ae96530b1e1e0c2158215027e522c86397db210e692c82097170bf55a4e5cf968d3112575cc5b936d26e24dd49a5913d2d253b8e4ae87830dbe20a47719468b48f264ca7dd45729f624144ca96532912163c4ca88250f06515c4ae9a470ae642eccd4940522c24b34cbc57d9933210ac4ca945713222094bec8989027e4554bec8989072a04fc01c95af042a55fcce68ba11a3a332c4c8899513261e0c9028d07338632dca548999085630bc6a29457176648249c899a9289e43ec980948b2346300cb9e81b1036661d4b468e9517da4d0c9419477267262c4cb496791d6a59cc7cc8d2527ba58ac7f08989027e096c913834930fa361c6d39889258e5684aeb985526e945564c681a92f12571c4c391d322aa511c264874d256d5f66ce189992fb2264448289950e9a163c4c681a9104a264c21587212fc665f4a0e970f1dde261c89985d323a63d4c04f94f3285e6254d1183750706460c4cb95c923d24f34876570f9322515cb87898d035220944c987830e423f3481e93070fae4584817911920ea25344ab822d2986660484b96710bf644cc302860121f2410c7c08f052a515f664ca8ed793226454b8e93c12c854ece4c8971d276544664c889870902425c2ba88252e3a446476b8f6d2fb248f27f0c9971fc2250c089949d1f5239dc81e53b3a8ae4ecc4c3809f0ae6242cd23895d132e156cb5689432606210cc25902d28163dc426584b12caa5a14a6285ab20ad53664cb855b11ca536442194570b1e10ac4ca98572ffe47344c3809f292a3c9ac2bd8572d2a573281dc13f072a00e410a83190856027cb3397d5036206cc81d8e5cb38726543a189990856) (q (ReplayFast.packedGroup 6 0x265c1fc825f0632085401c839f2e8e584cc5297d52f66469c74690691fb53b5e76b8994b41f2644b8e93c1223e60baca0c327328143ae8759a0f131143ae4cb95b921d65d74b0950eba1d62642a07c743281d56e6ce18999132656e4a30940132165152d22cbb313122e7c90f968d348951564c98943131a30bc4ca94571766261c597809f045a4fdcb91821520ae1e0c2d598c7132251e4a2a8995318e26444c98783165e5c8c01c894311ca058440997712d3653bcb578fd723e6624ccae545597425a34a2a9a44a80350044c48993132a51844a1858f11ca538aa00c993321608544c98995240a5184adc898d1a0e670c617899928ae2ecc4c38b2f013e08b4a0093f72a26415ca8c8fb70b5662b4c639687199a38dcb9a9461132656e44ca99c3130e027c10a8999131a08b482b85ab0f06250ccc488752bb55cd66c297351a8a53544ca98c71322482c666913d2aae32dca3b9881310e59ccb11962b1a3a3492cc3d5c70272661aa30d5b9180a264c6179457176651844c48ba120165a34c07993731662fb4a045937985e51845d0900b2b72515c5d999c313265a34c078fb71e665464c569687132a1e0c9028d871a0e3514c9b90eb132564de4c88ccd241638dcb9a94d51a3a50f4b3993252c563494c409477196e1d0ca7754619326642ca308d1d3386515c4c98995240a361c4cb95b9131a341c61789991a8a2ecc4c38b2f013e08b4a0093f72a265c8c7db9519042a64dcc569057084e10840ad90eb13223334968920b28f265a483d94d5196e5dcc868943d2ce66184ad0935d2166605cb598d972ecd6186c30993b311d518668e89932b72341cce194571b0e30bc8758991199a482cc8592051a8a2ecc597940127ee544c7db9519268662b4cb48e3729aa50f4b3993252c563494c40947728c232dab91cc05131a2ecc4c48b9f306a4ca4b9155b993262654adc972b284d5156a2a946532ad634ec638990ab73264cc8595b917422654a2b8bb3165e4fdc994948931a641b45e28bc728aa51943078613132640f43c1895d2dfe2084c27927aa0db30bc5f6906cb1a7634c9058d1d132626543c199c328ae52245d98b2f27ee56e44ae90e3178a2f1ca2a94650c1e184cb7f903d1042613c93d50e3a6622e8459793292a2630bcc4598ad1f825a1c6cb8d87132e341c4c990eb2eba333465b8e3728ee620487158d3932643ac4c857979b2e361c4cb8d451a4a5e5cb3998d320ed56e6a2b95b9132a264c4c39915299d51864ca8743281d590e071993aa99f23fc2c794cf2dee590aadcc09f28ae64544ca963f2bd252e44c984b910261af42c788ff0ae642ec3c194892ca6590cc7295692b72118498493eb2266518430280e921d217ead07d63f132a57a44099a0ea1c7349468389931a8a438cbcb94d52ce64cfcc69d7672c564d646988d332c2e4d743fb98d32165670e61789991a8a2654a2b8bb30856670c65b94a92fb22174199833f0682265c6c2915d1b2e44f48e783192522263460281a921f63a9c4c48b9f130e2cb490f96d327ee544c99498352a326914a28952706fe0e041b893ed11ca48ecd2f926917da3bcc8ff95ad052262249ee95e324ce250c4548d091ce2347476092e32bae5f8c91694d5287a3da416493552ce63494bb39862a523473c4cc97d9067e0d048ae99c308564a441c0949506e20e04a2b88ff0ae60c6419f834122ba0ccc4cb842b0b1e2394c2b915b239a40847dc910b2b8e41d4b2b91d30372536c7f3895f27ba548caf154959312474487d949523824f944c34ea788563a9cb7c529193325f641998997252226428e7c9992fb20cfc1a0915d0666265c42e842b132a264c4a191cf131a06a487d89890ab64ecc2c7838106e22394af19a5f1de665ac93493dd096e47c43c18f0ea767473c4cc842b2fb20cfc1a0915d131a43ec4c4885d0666265c4ca89910b1e239486f51cf93325f6419989971326250c19f834122ba10aca2b8573239e264c4cc97d9067e0ccc9d988ff070253628e7c989042a00e41ca813f239e4744abf90872b5e57348e0954911fe44cc81985f50c224b84c1253b393325f64199899327662652becd9c3133210acbec9209131200e409f9733270226544cc99c32fb248244c4813f042a67341ca80392b5e40ec4c3882906321b7c266940304fa4d3c47f94a72e56210c4ae95d32fea490aa01c99933865f649048989027e0854ce68395007256bc81d940313214e064c681a927025c6c86d827d21a66762904d7d9338632dca548999085630bc6a2899528ae2ecc90f96d3241226340d490db1b2e347420284032702482ca798987165a20a491d93f72a26163ca8c98ad2a4e3d3c4cb8d85227a239442196a5199a5dccc06827d085604fcb99971b2c7160365cf9329348a51dc8b4980d264e5354b3993552ece56ac807981728b6519cb0c8d093102349487a962aac3326543c1961922915a9642188e50e9a5a927a7c27d133210ac0d490db08060c641c6825f1e9e4e8cbce996531ee0b140a992872b8d53ce13e81a9063210ac04f9141045a53cc9f4942f2f16086486985ab2a36094c14c8297007654ca9c0d7d9133210ac0d490db12be26544c89381132e1d34cdc53819322242c39088252e3a06a42159381335a15bcae991b30f9e5e6477e84c91e02261c04f822d29e650bc82594c502aa) (ReplayFast.packedGroup 6 0x1694c168992a9a3670c356899513261e0ca6891f5132626644ca878333861ab447f85a52f123eac4a197eb11ca210c85f855b346e3bcc7ac98469f5747d487599c313261ab44cc81a9132a10ac3c195f32f124bdc73396530b4a265c7d598d30d8e56e48b5893b205e6054c7289971f165e2411693091042411cb8494291f0e49aca9b95492c623f147fb807d037a012ca8d8e391ed5634ece189930b4a1ab44ca8783305953464c395f3932a543441490c50c4e4de4af9582d932a60b435255b98b4a264c4ca97f11186538a875c9911f9e264a8fac98d3262670a7c5c31f073a10847c553b18da218749d859c3b38647d44ca9a17131200e410a884311fe2664875898d035256e418c94d1284a634c4c397e32e666444cc494e1204e5f3cad682532a7e261cbf18039042a0c640fd949f2bcd54fea9f901b20ae45747bb92eaa0af01cc4ca89871052085482b80c725d614ac7358f77246e3ee4adf549f80e23ee4a4f80c6b2232654ce195b921d626348fa899931a6210ca1285a125d72654ae9898710524bacaf984ef32215ccece18995133256e4875898d23ea634c4c397e311fe5344d0b89892e6600e410a884303520c64cc399c32b7247d44ca899921d62634c6989871052210ca1285a12ba64524af984ef3221661ecc494e1204e5f3cad68253058e0b14cc3928707e6100c976917705aa579cab98e8323a1634ed0b8989042a06a404f822d228241c42d595e731a547d68fa920b3386515c61790eb176656e44c6963f173e402c4c4921f21063ccca8c98ad1f6e265c12f8d87063226646a28995281e32dca93942f323a20a4bbb8ccd2ee639ecb0b8d1d268e5354b02972300e61084213825f131a0c64b17945903ae073cb0f94eb3282458ab91cb2d2e4651dc8b493272ce64c94b158d253102642c68456059f2658147544e7b985e43aca2b8bb3338656e44c6963f173e402c4c4921f21063ccca8c98ad132a503c65b8319132e097c8fa991d2eee3334bb9858f11fe5b2c7db95272416361c6a2988f1cf62654ce19457133256e418c90eb131a58fc4c4899704be163c47f91f5281e5b2cc8e882933061d54c49988f185e2ecc5cf900b243e420c7999519315a32dcbbb8ccd2ee6482c6c391411a3a6704b6b95f52f0a574c264914920aa44b48688d971a8a2ecc5cf900b1312487c8418f332a3262b465b97731f6e549cc9c94d526aa4d7485998172d661af49cb98e92ecd39ee596972328ee34746cb937eac5f263403d822d035258bc73d8ea9079649e2ce0c99707f255b4a579388b30723fc2c7899707f2097ccc1991b2a6a3e4cb029106aeef2654a0788ff0b1e1d34bbb924f3382646c165911f1db20a3ac8ec999285e108421399c32b720c644cb825f28ae43ac4c6963f1312163c47f91f5132a503cb658c2f17662e7c805921f21063ccca8c98ad1f6e32dca93920b1b0e35144c38b2f28f208b48a097231a3a623cc8e910d013e0c644cb825f0b1e23fca0796cb07f21d34d1a99833236415c94a8e8d2ada54d41098f6f241a601a886cccd28ee365c9bf542fb38656e418c899704be515c875898d2c7e26242c788ff23ea2654a0796cb185e2ecc5cf900b243e420c7999519315a3edc65b9527241626646c381a9180a351468e8d97285e44344ca882913320fe43a69605268144366669773221a3914b0b9843268e53545f6974ca21b30bc5d98b9f2016262490f90831e665464c568fb72a4e361c4cb8c05131a3514c47910d348a34245f694091c8150be4cc90eb131a265cadc8d971a3a670c18c825f28ae58fc4c4858f11fe47d44ca940f2d9630bc5d98b9f2016487c8418f332a3262b47db8cb72a4e482c6c38d45130e2cbca3c809f228250bcb91988f346a3ff2ba6ccb7199a5dcc6cb8d87132e3514a04974d1cea51dc8868d0922d25e5cb46989d28ea62da720ce411ce95b2ea7f96cb24ad68d6a0788ff0b1e265c1fc825f0e9a68d4cc1991b1cfe41a4ab651f5985e43aca2b8bb3338656e44c6963f173e402c4c4921f21063ccca8c98ad1f6e26544c88ccb23ea5f8cb8e997d130e2cbc8998479013e08b4b91989530ce34743908995104a1d3447f858f1332265c1fc825f1b0e3514a0799c13306646c65b911f1d1a51dc3cc974f3142365c9bf563fac7e26644c88905132a1d344cb839f007208541fc825f03520c64bf196a1130e027c11697d520e2682ca838e8d2779579e42183192bce68a4cc550ebb38643ac4ca95e9132a63e4b9596aaa1d756e44cb90eb279664544c4953d2c2558fe4cb95072c256456a2b899521d6163c36f991511fe15cc4ae963f247640d4b7b984b2ba6419cbf353cba8ae43ac4ca95e9279543ae87595b91332265c1fc825f0632261c04f8ed71312640c10a8039073e5f54d0797ef314a469c883906927123d44a9a5a0fb41e265276bc99928ae670cadc90eb1a12261c59789951dae4f046669747185e2ecc9fb9331243e544c5cf9329311662b47e092d11b2e58fc4ca90bb2bd252e285dc58f11fe15cc85d8c2f17664fdc90f9513173e4ca4c4598ad241634744ca94891332265c1fc825f1b0e0c646a2907b331e646cb948cb711be239c92b95492ee655d48689969287a5354b39976726b24d7485998172d66468435e919eae8f265cb0987432e8d4f064ca93c1305e56f488f5747813e)))) (q (q (ReplayFast.packedGroup 6 0x59b44c356bda9c6670c4ca91ed0f1e61644c6905911fe215cbf196bca3db670caa9899720b2264c8f695072c2547b68f68990a0b34164aa9899711fe670c4ca88571312163cd0090cd3362538c4a89691131a643c31193850ae656344c3899322d60c648a595f7312667eca5c94af1eea132c9c4968523be666c1ec90211cfe571aafbd9c31312215c4ca9691131a4e144c9914b0632643c4c3809f0c4656348b589512bee4164aa9899711fe163cd0099b129c65af413e833323ca4e8cc75999b3496412c8105691b38625444ca879720b2554c4cb88ff10ae26242c79a01219a66c4a71969131261d543a994b91f625b9c7ba899322d60c648a599c1295e53fc722947900e6653c41484c91f455a464ca99c320b22624cd888ff10ae163ca7196bd085609f4b4899c3132a4c2c49988572cba18cca719553132e262447f96bd0666416413e909f11ce237c4a8858f34024334cd8831922964764ab09a3f1fce5bc4a3c94bd1f1a476ab48d691130e520caf551dba3b64452985d4e32aa6265cce18857132a262447f96bd0666416413e858f340266c44c98319347e5a44a3c5059932a670c4c8874d1fa1554eaa9898920b2670c985893110ae538c4ca8797332e5914319898d29725f8ca12917b2bca5e0cb0493dd2e7d5f8ebc49691130d554ece1930b126223fc42b89950b1e2394d1b87a50c66554a82cd9c3132a264482c8989042a24c442b94e30f2e5f8cccb96451e72261c8e0898d29da631c9a285ab31455cfeb9f97cea3d709f401c91eb2ac6452c83154f7827e09f401c8215013e0c64b0994f72faa526cce6901aa9c75a2c4ca5091a1222642a41c9931266204ca4194e3018603141cb8290b3872654ce190eb10525cb4cea8f57269943ae4c390eb0632670c4cc899532fa169447f95fb228251e4ae697ef342e210ccf59a19204e2624c3896c1339e0854af3953aafdf261c875899932fa57ec8a0822d0632265c12f83f92fde43ac4cb825f2b9a261c4cc997d2bf6450447f99c30b4a2654d269841262e217419e954b30e2572a98bd5cd33862654d268cb7262e515c9d8921f165e4fdc5d9941532fa43ac4cb9613173e4ca488d9527130e57eca3c85a511fe0c6412f96cb311e3014c1a86ad1a3a26646c391412416365c6a2962911fe58744cc5629b3825b5cb148ccd2ee64dfca3b98373196396c5f69888afdf2624c8180392fde0e7c834966305364e24746971eaa7754eca84561d8632265c12f96cb07f22654c4989f932365e7c1479535017e5872ae6d97d130e57eca3c90eb133245040d499c30b4a265421595cd2f12456c4c498830d5a5b4cc2099a310863c7c47297eb2dea1e647ac946cb34709f418c899704be0fe41c699a32ada406c4749269053557eece199311319573602595ccb2fb43acce189951322242ccbe90bf132e1d3442d95fb305e66e44c6597da8ae2644485898721d6670c4cc89950e9a5c74412872132fa493cae991332152447c7b695cd08564364a1890af2282456cc4150d993222094485898d21b24eecc86857334865e648e484c52f2a58da875d0eb131200e4a2b88ff338616944ca89931cce642c4c386d70f0657ccc7e8829218a650c51b8f351f264de4bc298930ea652e445f96d7052248e479193c527ba40f432b949cb217264cc858993132a1e0cce190eb1f9e26444c4803911fe1694c1694e1305a264c4ca8783338616948058d871286583c4219a19322e21d4cc9949ca01743ac4c4839f28ae2ecc5d0900b13265a34c078f33338660b43689519132a1e0c8fa8fcf132251e479f8cb7199a4c5c9059343240a341c68e99691b2e3514a6a98bb3396550c88d977321a250f4b39976726b24d7440990b3203e605cac290f6a9c3265c4a1960f108642fc81398a7322e664ca7094b92a163bf497c582db386264c4ca87830d5e60b2c5dc993132a1e0cc4998ba9ccf43ac4c4899923ea264cbc4990b130d43ae47f99c30b4a26544cc91f50352264cb2990eb1cce534442e9851298a685c9d09871284a48544cb98930ea652e48c48fad2a965da497c8efd130e00bc02593d332124bdc92599932612542c49d91dca9a3670c356945711fe16944ca94d12a1a515c4ca94d1342e670cd268cb71b0e4ec460290eb2416264cb2986ad243e365c68393171a8a2ecc902878325ee57cc59793f72a2654647e78ccd305a4d0c3638d1d32d25354a289457132a685c6c38d4521d6482cce1931713263f3c6669343240a341c68e996929aa47d44cc86ad1cce4ec44cb9a4d196e3e2c11687832be651e4c1686c717662cbca8993f72a323014b298d97073e48bc21393550f06369c6d492892d7e5b429aad35526ba42ccc0b96b32ece59cca1e90d12ee65fc44099893203e672cac298d92f522fb4a04522fa8ae2654d0b8997073e08546c38d4521d6482cce1931713263f3c6669343240a341c68e996929aa47d44cc81a90d5a399c9d89a4d196e1e0caf9947917662cbca8993f72a3230146cb922f02b6590cc47935526ba42ccc0b96b32ece59cca1e90d12ee65fc4c4999cb31b25ea45f69408a8a32e7cc1a932928a25dcc868943d2ce65d9c9ac935d2ad23b14859550d930e543431386292f0a42a4ba094baa98b2174c2886ad0b4a10ac1998381132e250c78f862925f23bf4a629150ae8311ec2d99740b05b) (q (ReplayFast.packedGroup 5 0x27fc12f95baa2db524c4c95377aaa6532c9bb916d1eaa26529bbd18b071a0ccccec827d1312554c4c793770d5a23fc2d294cb13260c644ff825f2da65584bcd93a3132a3f9c93499c320424e5476692d92c9223044c397ad347e180c73e8f7d00e663ac955895f2a8d462eaa98989132e3b344ca596da96609f416a82d32d0265b49cd84252ac567664c895912995558ea598395007209f416a831905a6558c81099d923160b8416d82c5058e6664be09152a997554ca65898f131a18742d2992ca997532c4ca5493aaa61e0c7aa59c38d5a5fcaa65d4cb2aa61e0c7aa54cb932a554c4c794cb0b4a670c4c994932c26265c47f9595314d524ea4989992996554c4c785a53386264c18c89890d5a23fc7669841132e484412f83f9220e3aa431496cb2f0a52e4b6b93a12a69524eaa98eb0a997532c4ca4ecd931e42fc76654cbaaa6532c9ca8986a997264cce1827d29962624ab1825300726764aa9898f0632524c4cc96811e064504a59999f23164e6cc6f967f084a58e4114821f20c6567403d81cf1cfa62ac8be567f84a626644c494b32736637c8a0915b23160b1c1629681007209f4cb6967f075650e417482f31cf1532eaa9898f13260c64ce1827d292626642c586ad2996109420f9559130e49dcb0980392ac652cc4cb99d904a642fc163939b31be58e4a9b8229043e651cb7695250c523c7a93bd553131e1ab4aac89930632670c13e94931332261c8a0858b24ee097c1c68ea91fce5b24ce05277aaa6263c4cb90bf1d99651e1ca9153328e49da766cf1f1d9a3b54c9e54cbaaa6263cce18993063209f4a49976f2996263c4cb90bf0c523c7aa65c98f0d5a48aaa49c9930c56524c3cb899704be0e34a6593a5333539e6ccc821f20c568be4c8971d276a68bace1c9952aa6263c4c8874d0b4a2094ce186271cf260a427d945eb387554c4c785a532594eb631386292759637ec6f8998aaa7554cc9899c32aa63f44abc89929fa3554c7e899c3132a5484bd89789132a554cce188572a42478cc499871284a5ec418c898d1fa223fcb8190cd218651e48548f7533825a2abc4c9892c26524c4cb5521931a554c7e888ff3386215c31589952a422634ce19553132a5e244ca99c333623f4413e831922964f64aa9970328f2215c2d2862b071a3e247f396c92996497c7465789a926265aa90c989042a04fca90898728f25e24a7b980523d53f464ca99c313221d347e85553b3862654aa9899720b25af4c4987430eaa1d4c74d8fb113255af6aa989972d7a640ca7199c3132a47b43c79859131a06a44999059042a23fc42b965d2fc618cc46795e50b563de48ae9071045a) (ReplayFast.packedGroup 4 0x393c1ca86af299609f4c989677131a5d4caca992f0b4a1abcb3b92350d8e5d543149595211e4bdc42192c12fea5e7ac97c9970666097cc97939f1c665e7abfac8ff10865fd4932880d27b63d8c45099f50e3e6984a6b56538d5e532c72789892ca610accbf8e4f2996594c502842b13121abc13e96d30b320dcc892960d2eca423c9cf91c1131a474ccf791a52f3e4edc79a880d11fe4bdc8538ecd0d8e261c4cb91d9347e097caa08ea900f63f9ccf08fb307966604a3788c11e1622d4728597f932612e4409878332fe4b5cb199833104e20842c5975529ae48d480a92011e5e3c2c7b8864f309e191c2b48e88aca72624b29967729961abcc98898d2fe626242cc8e4f2da6467c47f827d1d9a56544cb991b0666097cbcf97a331063cd4c7588c133c1594e4c984b910261e0c96b96532cee23fc97b97652b2a64f436395f910b22084ca493eaa9975a2c4ca5553aaa6263ca6591732aa64ddcc55898ca2e7266431587a122e54dde4ca9377272a524caa9898f11fe67642d29613132e210cc5394250ea65da4357922aa927524c4c95395a99667649bb9553272a261ca5989930f363d52a59d4b305aa0b4cb40915b2736558c1d5996cb3df1d543a999eea6ef26544c49553131e4ddc8c586ad30821694a659233245618a485494b922da))) (q (ReplayFast.packedGroup 3 0x5c7484894d6a75b4eb4baa4f7d9efa59dc4c74f7d932a1abc7be96532a0e169435796532cee48d43639595211e23fc97b8f59108649949609a37216a5e7c40693db2a2e3d8c9645507aa0e532c727899706663a327bed65309663df4a658e4f04fa264c3f188130f0656047f4993322ae5e948b593dd0eba265c1998eec9d1b532c7278997071a097c1fc8e8d31853d663cc8f58aca7594c4c987832cee3d52b29ce4f2ca60e54a65827d326210ac50297550c4e18a489495952f3e3cd440991d91c9e532cc98842b2b2a5e7c97b86af0b4a48d436397550c52189c42192c12fe947664cb91d9021a04249cc5931aca6) (q (ReplayFast.packedGroup 2 0x264c3c188130e9a2022b45d68b2cee3df44c88e4f0856263cb8e93acacef59dcc558eb11efa264472795911efa5c748488ed529ad4246848898f217e3df4d17971d276a574c3578991104a1c842d2981d24ca437c91a92c1101a21ac36385e51ec6486aac8c9972b225dbac55d8ab131942467be89911216) (ReplayFast.packedGroup 0 0x4e7c4c59553132a3df44c888252d16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800000000080002400000000000040044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800000000080002400000000000040044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800000000080002400000000000040044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 102, 154, 157, 175, 215, 231, 235, 250] 0x400088000800000000080002400000000000040044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

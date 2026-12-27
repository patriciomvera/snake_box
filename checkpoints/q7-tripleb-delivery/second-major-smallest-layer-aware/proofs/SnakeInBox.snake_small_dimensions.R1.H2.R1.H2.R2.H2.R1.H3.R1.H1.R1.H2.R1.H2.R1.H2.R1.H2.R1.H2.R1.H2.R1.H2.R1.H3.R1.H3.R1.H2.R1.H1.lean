import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xeb5cf252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11a804)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x10615f) (leaf 0x11e635270)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x105e04406)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x123816)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x139e6c280)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x6704e)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc4581300)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12de54278)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11161b268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe05b924c)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x145683286)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12c828)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbcd722e2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xde19c27847)) (.fork (leaf 0x13e2744d81b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10c611266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12589a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f677282)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1322240c809)) (.fork (leaf 0x16625449883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb212423809) (leaf 0xffdf83ee)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1346614c0)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de39c678c7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x116e2626c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1288a0)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x14585a)) (leaf 0x1de3ac6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb7d68236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12263d272)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x124818)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x13be704de)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x640a813024043084)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12f82e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc7d8830e)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x13e84c)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3945a8a5)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11462126a)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x148689288)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x85)) (.fork (leaf 0x19a2744680d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12d8aa)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x129e4c276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744d895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14267d284)) (leaf 0x1f63b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x122814)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13766727e)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac738e3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x14685c)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10ea1b) (leaf 0x148860))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xed5d3254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb5d64234)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x139842)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15a29416825)) (.fork (leaf 0x1422644b889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd55a3246)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x79072)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc658523e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12fe5827a)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee35c5b897)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1358ba)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12781e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x146685286)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0x19a2744888d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf4de2258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11d88a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13b8c6)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10d613424)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xdc5b124a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14167b284)) (leaf 0x3d03e0780e91c832054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xda1341680d)) (.fork (leaf 0x16a2744a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x101dfc260)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xcdd94242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13f8ce)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11862926c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x14ce9228a)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 44 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13623445883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf0dda256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb9d6c236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a8c4)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1722dc1c837)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ae0e264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd8daa248)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13de74282)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12620c09803)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xfedf63ea)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc9d8c240)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13365f4bc)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe3dc037e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14968b288)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x5602c)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc2d7e23c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12be50278)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2844e895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110619268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x143856)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd1d9c244)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13866927e)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb1d5c2b6)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11c63126e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe95cb252)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12a8a4)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb4d62234)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11f637270)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x106e06262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd45a1246)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13a66d4d8)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x6d05a)) (.fork (leaf 0x10d18f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11f80e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13d8ca)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x111e1c268)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe0dba24c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x145e84286)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 44 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x19a2b44688b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xf3de0258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xbdd742e6)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x126e46274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ce12422)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1428d4)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19222424809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x130830)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x134e624c2)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c668cb)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11762744c)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14be9028a)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1922a444809) (leaf 0x149862))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12b8a6)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb8d6a236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12363f272)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd7da8248)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1418d2)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfe5f525e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x120810)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x132e5e27c)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3ac568ab)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe35bf37c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x148e8a288)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x87)) (.fork (leaf 0x19e2444788b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf7de825a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11e80c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c848)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e440879)) (.fork (leaf 0x13a26c4a88d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1348b8)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12681c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x142e7e284)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744a815) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x129822)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee5d5254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb6d66234)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12163b272)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xde19c17827)) (.fork (leaf 0x1422644a889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd5da4346)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x610a212422843084)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc758723e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x130e5a27a)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba36c4e89b)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x113e2026a)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe25bd24e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x144858)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf5de4258)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xbfd782ee)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x128e4a276)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14426)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdcdb224a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x141e7c284)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1025fd3f8)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xced96242)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x136e6627e)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f63cc6d8d3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13783e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe75c7250)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x14d69328a)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf1ddc256)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xbbd702de)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x125643274)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xba15426845)) (.fork (leaf 0x17627c4e89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x133836)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd9dac248)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13e675282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18620c21803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x107147) (leaf 0xff5f73ec)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x133e604be)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da394668c5)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe45c1380)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x149e8c288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x5b036)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12e82c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc357f2fc)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12ce52278)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdfdb824c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x144e82286)) (leaf 0x1f63ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd259d338)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x140850)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb2d5e2ba)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1388c0)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12a824)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb4561234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11ee36270)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x106605262)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x123896)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x6a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc4d82302)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x13d84a)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bf))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11161b434)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe05b9370)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x145683504)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x19a2744688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12c8a8)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbd5732e4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x126645274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10ce12266)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xdb5af24a)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x142854)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15222414809)) (.fork (leaf 0x1a625449883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1005f93f0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e6227c)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11762726c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe5dc4250)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1458da)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12b826)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb8569236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x122e3e272)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141852)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f8ae)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc8589310)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x13e8cc)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ee39c5b8a7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe35bf24e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x148689510)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 2 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x7)) (.fork (leaf 0x13e2444788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf75e725a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc157b2f4)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12a64d276)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023c440871)) (.fork (leaf 0x1422744d88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134838)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b3364)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14267d4f8)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x150870))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1035ff260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x122894)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1376674cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3cc738e3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x1468dc)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeddd4254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb6565234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1398c2)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd5da4246)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x2102202402803004)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6d8623e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13065927a)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14227c4e89b)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11361f26a)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12789e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x146685508)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44888d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf55e3258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbf57723a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x128649276)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10de14266)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14167b4f4)) (leaf 0x1101e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1025fd260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xce595242)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13666527e)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 41 4 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15623c45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf15db256)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xba56d236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124e42274)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x20230440841)) (.fork (leaf 0x13e2744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd95ab248)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x10616f) (leaf 0x13de744e6)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14620c11803)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x105147) (leaf 0xff5f725e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xca58d240)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133e6027c)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba354668c5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c124e)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x108177) (leaf 0x14968b514)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x5702e)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc357f23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12c651278)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2b7))) (.fork (.fork (leaf 0xe214427811) (leaf 0x110619430)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdf5b736c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x144681286)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x131832)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd1d9c336)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1386694d0)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb255d2b8)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x138840)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x20220438861) (leaf 0x150e9a28c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 9 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xecdd2254)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb5563234)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11fe38270)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xda19416825)) (.fork (leaf 0x13225c4a889) (leaf 0x152874))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x107607262)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd4da2246)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13ae6e280)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x72064)) (.fork (leaf 0x11018f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11f88e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12f65727a)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c4f897)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215429845) (leaf 0x111e1c436)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba372)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x145e84506)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15a2744888d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf45e1258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x11d80a)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x103163) (leaf 0x13b846)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10d613266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xdbdb035e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x140e7a284)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1308b0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13f84e)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63ac6d8cb)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x117e2826c)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe65c5388)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14c69128a)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e4748d9)) (.fork (leaf 0x11e23445883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf05d9256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb956b236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13a844)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22e44c889) (leaf 0x154878))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd85a9248)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13d673282)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x11620c05803)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xfedf625e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x120890)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13365f27c)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1722dc5a8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x148e8a512)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x4f01e)) (.fork (leaf 0x19e27c4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf85e925a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11e88c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13c8c8)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10fe18268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x142e7e4fa)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4c897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x103e00260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xd159b244)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb155b2b4)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11be3026e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1298a2)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee5d53a8)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11b806)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x121e3c272)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xee19c1b827)) (.fork (leaf 0x1722644a889) (leaf 0x153876))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd65a5348)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13be70280)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2402803004003004)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfcdf23e2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc758730c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13165b27a)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da394568a5)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x113e2043e)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1448d8)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x5)) (.fork (leaf 0x15a2744680d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12d82a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc05792f0)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12964b276)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x141e7c4f6)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2744c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x102dfe260)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcf597242)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e664ca)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728e3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1378be)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xe75c738c)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63cc758db)) (.fork (leaf 0x15a2444688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf25dd256)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbc5712e0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x125643484)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda19426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1338b6)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12581a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ee76282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x12222408809)) (.fork (leaf 0x12e25449883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xffdf825e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13466127c)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3946a8c5)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x128820)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x149e8c516)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6604c)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc3d802fe)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d653278)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110e1a432)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdfdb836e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x144e82502)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x105e04262)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd2d9e33a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1408d0)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb355f2bc)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x11de34270)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1478de)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387c4ff4e879c3e27f2742ce1f13f53a0e70f89f89d03390c4f84e7f9c5a266a73ece2d133139ee71689969cf338b44ca4e779c7225e2719ce3312d139d671989669c6b38d44ad4e299c6a256271ec94b1c7a38a449e4e739c7a24e2738c8310c3539be41a84429cdb20d42204e6b906a10fa734c83304b1399e41980949ccb20cc0494e63905e012a730c24d0c32211a72fc8031cbb18c43c04e5b89e613d442a4e59908e183c3c987729caf038441b4e55964e18cc5944e53961238245854e518d461a9442a4e4f82fa20ea726c8331c5e04b2725c221107539263ee883b00b62102723c83f052233bc14c4e459072159445d85629aeb25c44b98e2588ea02244214e1f93ea381c4fb4e2194262854717c83b025614b441e4e2b940622245024e27945e28c4711c157107538c65108e0f144539064f089df110226d26b9c9c90196272a721ce4313b627244e58e371c8638ec71689db1ae6262c4cd89ad1c8638b471c89db1ae627744e089c3136a26a44cc8e41131138de4cf887f134135ce4e589c9130221dc4c14e439c8635cc716899d1c76263c71b897f1c6625bc7188e231c4e38ac7178e211c3e330c66088fe9c3f387c4864e219c42246a717ce2f124938ae71589329c4f389c4a14e239c46254a718ce3112c135ce7168e3b1c7238cc71a89b11366267c4d0899b131626344c0898312f625a44ad8d731c52389449d893d126e24ac6ba89289ae7252c4a2894701a235ca721ce2d1c7638e44e289c7136a38fc4d6899b131a39064bc897110e225ca71fc9b5133e21ec4d04e3d9c7a249c70189289c7b38944954d7389a620da716c9911c1a264a71dce391c6e25f271cce391c7638b47148e25129a253c4a3893b127a24dc4958d73125138ee71a895c9c7338cc4b54e379c6e38d4718895e9c6f38cc4b64e3592aa382c4ab4e3392c638144b24e319c4638b44a84e239c4e388c4a04e279c56389c4984e2b9c5e38ac4914e2f9c5e38c46608cbf11f938c670f890a9c5f388448c4e2d9c4638a449f4e239c4e388c4974e279c56389c4904e2b9c5638b465f8cbd11f538b670f89089c57388448b4e299c4638944964e239c4e388c48f4e279c4e38a465e8cbb11f138a670f89069c4f388448a4e259c4624747128e27197232dc47a4e279c3e240a712ce211221388e7118e25197632e447b4e259c3e2412711c9131c4320cc4874e1f905e240270ec0091172002a70dc009116e002a70cc009116a002a70bc0091166002a70ac0091156002a709c0091136002a708c00510ca001a707c00510c6001a706c00510c2001a705c00510be001a704c00110ba000a703c00110b6000a702c00110b2000a701c00110ae000a700c835106221426ffc833105e213a6fec831106a21326fdc82f1066212a6fcc82d001537de40b800a9beb20540054df39026002a6f8c7e7001537be3f2800a9bdb1d340054deb8e96002a6f4c7490015379e3a3800a9bcb191c0034de38c8a001a6f0c643000d377e32080069bbb18fc0034ddb8c7a001a6ecc63b000d375e31c80069bab18dc0034dd38c6a001a6e8c5fd0005373e2fd80029b9b17e40014dcb8bee000a6e4c5f50005371e2f980029b8b17bc0054dc38bda002a6e0c541000d36fe29f80069b7b14f40034dbb8a76001a6dcc539000d36de29b80069b6b14d40034db38a66001a6d8c531000d36be29780069b5b14440014dab8a1e000a6d4c50d0005369e28580029b4b14240014da3892e001a6d0c495000d367e24980069b3b12440034d9b891e001a6ccc48d000d365e24580069b2b12240034d93890e001a6c8c4630005363e23080029b1b117c0014d8b88b6001a6c4c459000d361e22b80069b0b11540034d8388a6001a6c0c451000d35fe22780069afb11340034d7b8896001a6bcc449000d35de20d80029aeb10640014d73882e000a6b8c007082a00126b7c007082600126b6c007082200126b5c007081e00126b4c007081a00126b3c007081600126b2c003080e00026b1c003080a00026b0c003080600026afc003080200026aec00307fe00026adc00307fa00026acc00907f6002a6abc3f7001135561fa80089aa70fcc0044d5187e200226a7c3e3001135361f080089a970f7c0044d4987ba00226a3c3050011351618180089a8709ac0024d4184d2001269fc267000934f613280049a77098c0024d3984c2001269bc25f000934d611d80009a6708e40004d31846e0002697c235000134b611980009a5708c40004d29845e0022693c22d0011349609f80049a4704f40024d218276001268fc1390009347609b80049a3704d40024d198266001268bc1310009345608080009a2703fc0004d1181fa0002687c0fb0001343605580049a1702a40024d09814e0012683c0a50009341605180049a0702840024d01813e001267fc09d000933f603b800099f701d40004cf980e6000267bc071000133d6037800099e701b40004cf180d20012677c067000933b6032800499d7018c0024ce980c20012673c03300013396018800099c700bc0004ce1805a000266fc02b000133760028029000d336e0028027000d33660028025000d335e0028023000d33560028021000d334e002801f000d334600080170005333e00080150005333600080130005332e000801100053326000800f0005331e000800d0005) (ReplayFast.packedGroup 6 0x3d8e7058ce1006e00f401d80391e86337c6718ceb10763d647b18f67907e20e43e68f090c9e19d434b85d51aaa38046cc8845094e13027b2c83f1d8219d432688449ec7338467181f09ec322a41d44efd861e0e8a788c83f0cea1a5c7888efc9ebf18b46e587869ebb0f4c1d44f5b901618c43c186eb1e8a3d1a7acc83f10723c7c7878221106d3d5e7a28daf0f0d3c2e41d821b03e1399e7a18cef19ca337c66b8cd31996331c7338f0b01363d561ce825c9ea7211424f864d11da1c627a8c841071a0a9a6d9cdb31e9f1adc4224f4d9dda35643c34f259e4a3272790cf2519353d0e7a18f2107da21227a5c7910f1e2152790c8231e85397e24f84c09aaf195c3394da9861639326e8cdd11b51356641f8ddf1bc619c279dc5d5093a1302776c83f1ba637543384d55907217546aa4edb849e3b6a736c75b100a14a43c04da3896e12e426e4d558a9236da76dc617108d36de41c85611b6e157a7a2cf4510713cd63c188f30f0d3d0e7a18f3501b6120c01c8839007620fc01b8ced007a338c66f8ce11c16334c7018cc71cce1d1404c801b06020e6c76d87cd1e3235546d18e6d1e26211424f8657098219cc33a87191b3237246ed8d911bfa36e47004da399be338c01e8ced007600e401b8f350906036c7a18cc719a6399c04c801b06020e6c76d8da319c220fc78c8d55108220e43e6809700320c9c3a2883b1c163c5c76483931cca070c0f885d5093a152477684c10ac236646db8e011e763b346ac8d569e9314a42da85aa9b7320e42a385150abd3d1e6ce8f469b7b36f46dc855c9cdb20e441f87cd0baa12742f385491dda1304791856109ce39b46db8445081215f42bd8df10cea195c4224d598d7621126abc849199633241d383a1115a1d841924d55907220fc3e687451076193c33a8d551aae0894791868105f5355641d8f171d92355415087e1111a0bf46ac83989b473cd424187451b46338c670882103e13b6e79a80db198e334c2418e670136007412e8745107600ec41f8cef19da338c6728cdf19ae332c76d88491e323d2401d883f007220e479a80db09061f3478c8745107600f472f82251e463c8479a80db09061d1472f8cc719a6399c04c801b0602355c17d4f4990823cfc1c68e6903060c641a88f49108a127c32b86bb0e313d261d088489e8f3cec7004f218d061a0433a4daf9b5e20e272fcce319be33b479a80db198e334c2418e670132006c18087451d923cbc6aa82fa9db71d1441d84831c06332c76d87451076120c72f821b107a201c31886e90d6e211276dc8411e7e3cbc1c68e6904ae060c71781bf107a17ac4038edb0dd21af47904f2b90063caa7a1cf431e8e208c7a14f4787da21227a2cdbf1b7615727a1cf35007220e401d883f006e00f46718ce11e3d3d0628f8e009e7f21041c682a89e6f1c9c4224f1f9e323c7c7898f0c9b47368c35b88449e6b338c670883701b23cd442483ed1e6e07c279ec3bb074d3cee41f8f311bc219c279cc4671b22380431286f09e6f20944224e4d90920f4477d4e6599aa334c6648cc71cca393404d839d025d3cd640f88449e67200c7668dd71b3a3802798cd9d1e053cbe41d838d1d913cb6621835b18893be664383c51911397e41d8f171d920e44717838b1cbe3be447986bf1e5718c43744f29907e19cc47286709e4f1c2442a4f25992e386464c4db3907a201c76786ef1bae36ca791cf23106d36be6d78db10ab9368e7058e031076086c112883d100e375c3778ecf1e423b6c2d785291b453c8e26b88cb09b136ce7908edb0b5e36cc6d1cda31c013c862c385851bf93c7e2ea849d097d3c7625184be9e371cdc3784f198e4e2112772cdfd0a8a36942af4f0f9e123c3c2ea8ee49e2f061c41d4f15907a16c446c85aa9e2717840f94f119b3e36e47004ee99dd220fa787c1f51cae1784786c4bf119612f2785cef51dee39a63198e689e131c9c4224f078bc207ea782cda11c0136a66d48dfc9df73bec4244f039bba3802780cde51c013bfe420868b11ca1a2277ec839107e157433a8dbd1d813aa675488429df70edc1d44ef99d86397a77bc8411dea22841534ef585562102779c1190a4a211a778c091090a20f2777c22103f53bb641c85d50a923b8a775c3a510913b9677288449dd3192c773c6070ce53b9639384a7097d3b8e41c842d0f9a157a770c27304de37ea76fc847066e0cfc69083571bfd3b7641d81290716393a75ac2771d69375e3748dd70ddd3b6e41e88070b513b6641e811f039d3b5e2958dfc9dab15ac2b88eb69da708140fb4ed19c0e145c2a385129d9f18bc3744ecd8de2238c3774ecb8fc63b260c0883a9d8f172c2b985f09d8b1a3447086909d871d8c3b28dfc9d831a6434b8e009d7f37446fe87670eca1d544248847076a0e8a75ec6f111c61bba75dc7330e72215275cc3d5102220f275bc6f91d6d3aa675486d91d6f1bf47004eb584ea37ea759c83d07a23ac604781c69d5f1ab43578dfc9d5b20f40e7888f03953aae34788409d53210c36a8ddd0db13a9e16282c31bf53a9615782b51bfd3a8e65a8cc49ca7394c58a4ea19ca62c4a74fce5316213a767298b0e9d37394c5864e319c6228b274cce3114553a5e7188a289d2b38c45134e939c622892710ce21143d3a467108a1c9d1f388450d4e8d9c422862745ce21142d387e70f8a009d13)) (q (ReplayFast.packedGroup 6 0x18c43794da790e606d27bbc1d3021e06da776c65f0cca37f2795c05d10753d3e1ab83591bfd3cd605980b51bf53c4619183211bf5356642082a9055a21b43a288369b9f1a843548e009e8f210c36c88df0db53c5641b84db1b2a135a6c7c0590551355636a88429e9b1dc44234f398de63c043744d8d83a607326c8c1c70396346c7adc1d51bfd3b2e27f850110a93d163ca87910f1e1e4c70084f91ebb13ec42a4ee998861e5c6224db387021f3c41f4dbd908e0d64088833c9ecf08840a181fa9eeb15642ad84bc9b5b1414283885499df15d42b888549e1315cc2bc885499cb339441388449e67194c6fe4ef9990e322477c87ef10853cde2e185bd10a93d0e38687071c0133ae1e182ce99bf222c0c14ce38f321e7c42a4ce599c233946718037007a00ec41f80391072337c6758f431e6e3c647998f1f1e261f347848cef19da382c701883b1b5a3bdc7b78f75044a3d9c6d78dbd1b723b9441e8db3107a3ca4424883f1dd21824421884709020c2c1da8f5d0b5536b641d8ce119ca338c01b803d007620fc01c883919be33ac7a18f371e323ccc78f8f130f9a3c246778ced1c16380c6d6883b19c2338c01b803d007620fc01c883919be33ac7a18f371e323c7c78987cd1e1233b47058e030e823dd46d78dbd1e8a1f8c765818311163d6a7a2c83f10721f347898f1f1eea36bc7848dbd0e8220ec7ad883f10721f347898f1f1eea36bc7848f291e8a36446db8d6d0e823b942a28dfd1b1a3ce26d6c8411dea0a9c1cb86331b5a3d3441d4dad907a36b42948dbd1eae35546dc875d1bfa363c6c685b1044a07c26d6c83d107e3c246d688d30a563c5441f8f091e8e373c3ae878b1ab238046c986ec9e2b37f42338e01108a195c33a8ddb0ce536b641e8dad044a17940f84dad907e3c247a3883d1b5a363c6c6880b0b5136b641f8f09107a120440586ed0b521e046e78dac9d871d7c3ae8dfc9b5b36b46fe4db39bfa363c6c685b09eeb20fc7848f751089368e32a86729e1f0a9c4204e6d94d629fa7b6cab303b22ad2799c039107200ec41f87cd10763cdc7a18039007633ac6778ced007a00dc6718ce519be33847018f331eda20f47368ced0072338c6758ce119be00dc01e8f431c063394677803b1e6e3ccc7b6883d1e323c3c2408da29e1f00f401d8ce119ca00dc41f8f3719da00e46718ceb19be3d0c7018cef1e663db441e8f1910723c3c2f58db29cdb210477a8ef7054e0e5c3198e6c9b4720f441d88391b4636bc6de8ec31e2a08947b74da38baa17840fa82210bd6368a761c83d100a14a46de8f450b5a161c7614f6d90763c6441c8f6d1e2236bc7a28f3510723db47888f451b5e20fc7848f0d1e5236447a78d8d1b7237f279ac8411dea0a9c1cb86331e693d3e7a787411e553cce6708cdf19d63d0c79b8f1919ca00dc01d8039107233bc01e8e0b19c63cca6d1c4b9096e368c45f84e09b6720f46708cdf19d63d0c79b8f191c16380c2408db30e762112799c83f1e123db47868f4710063d3c79988c71b263bb43794f3390063ccc37687410c663bd278cc0e5106d3cde6708ce3006e00e401d8f4319d600f47058cdf1c063cdc78c883f10721f347898dbd1b5e20f441d8d551dfe12044058f769b9b21146e6883e9ddb3bb47004d9f8dba210a77dc30f1df537366e786530e3136463ee8f5e9eef20f42d5822503e13d6e41e84811eb6202c76585eb0b553c6641c8f13107e3c647bb8f1f107e20e43e68745107a12047a3883d1072202c76686eb1b223bb46e68dfd1c0214ac6cf85470b5a369c2af4f779dfe20ea7bac83f0c9a127c33a84c109c63b026e7c83f1b92373c3394f738de623243784d9b8c023724700847b0dd1367e6cf8d9b09793dc61af88529edf20ec78b888d1d913b0e4028ec31ba31e1447087889b7b36f441c4eff906e08840734f3b8a32144a783cc731c2e31d27b6c5d50bc207ca7a9c8450e4e3d4a780cd971e013cde7a18039107200ec41f803719d633b401e8e0b19c6337c6708e031076399479b8f6d1076399441c883f1c161f3478c8f070252086c78b4f079076086c41c883b1e0e1d1441f8f171d9207c47658e2f05423cec6cc8eff1ba13db64208f6d1076208410d81f09edb1f3478c8f4c9e6f33846718037007220e441d8f0719be33ac7a18e65007620fc01e8f371e193d36772883b10723cec6cc821b109220ec78b8ec91c5e04a41cb8d551c023bb46ac8f4d0f061d3c3b083d51df6211a772c21b03e13ce67948839107e37446d78f471c023ce43008ee49dff18c477f4dd19aaa3ca441c883f1e8e38047668f391e9a18046e88dfd0a8a157a7b5c64d0e313da66218c450f4a1e9c7004f11907604a410d8f169e0f175410d8f069ccb20dc11480e69dff132c77f4f0b81ce20da789c5d51e25399e41b887501c13bc67788483106d3d8e5d08bb49eb3302470a8c0a9e43324c7904f439e86209c4224f4390763d0c6758cdf19c23d647b284831ec608847334f6399c2337c6758f4310763d8c7b2848319c633b47858ce519de3d6477b8e651e2d3d9641b822101c13d8e41288449eb3338401b803b107e3d0c7848039107220ec675803d19c6337c7058e031eb23d9c7858f131ec60884112883709061d04422849f0982366441e8839107e1f34794864f1eca36bc6dc8f110b62363c6fe8dc90e31) (ReplayFast.packedGroup 6 0x3a367de8b4c9d1f3a3c7468e55165d3a367df8b3c9d1f3ef45a54e979d2e3a3c72a8b2c9d1f3efc59d4e979f7a2d22729ce531d2e3f8c57c4e979f822c1a750cea11d2e3f8c57b4e979f822c1274fce9f1d2e3f8c57a4e979f822c0a74ece9d1d2e3f8c5794e979f822c0274ace951d2e3a1c5058e8e9d2b389c51b4fb39f663a547468e8514113ece7138a349cf339e47d98d751cea38a47398fc4a1571d1441b82f90e8621026cdcdc71b353eae102820304123eac41c50a987aa3de26c8cd911079429e702808f00f1429670381510246040a851c203022a06d2850ce090cba18b42ff4f459c0e0c3408581029eef20e43e585250ac9369e0e9810f1b4e3dda7ccce031f313cee7038f3a9b1b20f408f8d8c9d971e3c3c88ecb1e89427e703814f024a040a84ec7c70fae1f0a84dc20503f5426626088c3098d425e0f9889503ed425641c816d110a05ba78cc3a51091399e7338f18a1273834056509187522122847c3a1109142362d6883ca11716bc41e50898b5620f2843ce130be142162b38838a1070b3c42150819c1217fa83fce170fd141f670c8818a0f7384432450798d12210270dce1b07dd41de7068498a0eb1b6c42150738dae210a838ce09047941be36c8842a0db382c22e506b8cf620fa834c679107d3b167628840a0cf1a4c4205065866e211a831ce07020541861668842a0bf0b44421505d85a6210a82dc2d51085385670a8306a0b3383c2a150579c0a01e282ac291107d414e7018034a0a3060c41d504f851e20fa826c7191089412e708826ca0930cfc4235047866a211a822c33b108d410e19c8846a0830cf4423503f9c2e0e7a81ec17f107540ee0b98838a07305b441c50379c1601aa81ac171107140ce0e4883ca063072c41e502f839a20f2816c2a5108140ae14c883ea0530a5c41f5027852620fa812c773108d408e3ba8846a043157441c501f8aca20e280ec55f1071406e3bb8846a03319cc41f50178cee20fa80ac2ad1081404e1518840a023037c41b500f81ba20da806c3a31091402e26e8836a0133814232500789c220da71bc4d7106d3f1e26f88369fef136c41b4e1d9c3a0fe2743ce871fee27a472089df13c227ac27588371396273c4dc8fc7133e02ec4d04e33933e268425788449fef3fdc71989cb139238dc71989c91fee401c7e389bb134639e47d98d751cea38a47e28e73126a219c49b4e37936a26e471b8fc6a00f267c05889a0a00b2f347a18bcea00705ac41c500184f209ec6fd4fff907605440918e4e9ffb0c4c6fd4ffb81c620da7e2cfc5129138ce71989d29df33be46464ff99df2322a7fbce3313a935d66ba89749f673ecc4c24ff58cea20fa7f9cc690fbe31aa7f8c1131a4a06d27f7cb7d056e2dfa7f6cab30b762ad27f5cbcd0dfe2f3a7f4cab30b822ad27f3c73b106d3f967088dfe9fc72bbc6b98aec9fc32b045618ab3156a2a9c44c8a9e9fbf2df434d8b7e9fbb16a441e4fdb852a20fa7ecc38f0fc621027ebcd111a1e393a7eac249059d3cae795843b106d3f4e0c2883a9fa3211c12483c3066d3f3e37d86f710a93f364238249076a0cda7e5c14d040607e27e4c38d028a0dba71ec65b084a19ca740c5470a9637f26b9c21f044e20f42f588369c7f082c0f94e2d829a07ca71dc2df0dfe210a71cc2a91081390e2a6854f1bf939f6423830f06e60cda73fce0308393bce08b8ef31071387e41f864f0f9219ea710c83d0a5216d42d64e318d661ac46fe4e2b96fa0af45bf4fc39f8638ac7188e211d12284470f8e7f1cfa390c71c8e3b1c5a27c44ef89f3133e38fc6b989a113c212c44b94d7392f226346b989a1133e27844ef89811306031c26488369ae7266c4c48999135e27046b989d69cfb39f44d48e811c8226f273fce811c8239fc4e089d91c8627ca715ce2714753f0e5278a4d1f8628f47158a3e9f873a245068e911d3238d67138a389d133a2471a8e3313b23f0c73f89c29c6b27bc71989d31392272c4f689e11106277a719cfc3137e26f471f8fc79cf626927e1ce7b1cfa26aa73dce7b1f863f1c7198e351f8a38f27e3cd7512ed3f0e7d989869f8b3f147e18837128a10ec4a34fc5908220ec4a3805f12893f0e4a28f2b128d3f0657d8e1315f93efe59a8e11166d3ef64228b430cd62d127bec84517fe1cf45fe4f879f0e3df44238c610fa6317a7c3c83f1f0e3df44238c5f0faa31827c3c83918be0e146304f7d98be36cc6304ef99df232247be8c869df3211c77c8c891f0e321a77ccef9109139de6528e1b194d3eee6568e1d195d39fe73e89af1cfe3ecc71d898a9cfb39f47dd8d751ced3eee7d989889f73071c41e4fb7824206240c24fb5956607b455a4fb393023bc44c14fb193be27847d7c5031f5b13f47004fab884212fa7d4c83f0cb21c9c21186729a3320ec0be8d1903013e9e7008fa59c1a37fa7d1c5b70b6a3b027d0c7d90f8e1f0a7cfc46f0b253e76621835d18893e6e3e587c29f33126c210841c9f2f38bc77885a7038d3e5632787c90f853e4e423877311be1dd27c8c6d310853e3e16082bf1bfd3e360e7883c9f1733fc68181b09f13343468481b09f0f0ee47c2cf7d108d3e0e1d388489f031d5c3ac8dfc9eff158441c4f7d8fda0ef44244f15906e136c78a8d4189ca3802723c83f0532391c423833f066e35046908dfe9ef70dc41ba88529ef3))) (q (q (ReplayFast.packedGroup 6 0x470e27784ed10a9470611088369b2f0ae46ff5181843646028bfc6e922fe1bcc6cb8e00a37f120437451bd989631347968c33186d46ee3019080a373021c8cf51b794ca066c53351b59566171455a4fb394a642fa720c37d077e386a748ce911c823eca8d9cdef10a946c65c391af96b62dc28d6ca650ade299a8d5ca650322299a8bbd177108146a641c851d0ade407a8d3cc27186d46962e38e00a34718a4700519b908e1f346d9919b107146865448a90a33f04540d750178d32405a8cecab30b8e2ad28cdc115208136766cf8d9d1aa946663039080a32f2f048cacba51759464e58b8edb1631464658b8e61163137e63798d970dd1462e2d9918a9b87370c6fc8854a31f27844ef80f701f237fa8c6c8370442403a8c5c5b910a946265e28bd8a30f2f645f45185962e44ec58c5183844246060aa81f0a2ff210431286f31bc2419a8b2d1651d6e1bba8bec21d03e14596464847b22c945ee80e8d83203d45e661d8c4aa2ef18c43ee9066a2eb38ec6ff5173a1de3df479290c31d323c84751517184163d9a8b7c5b71c0145b62db9076a2d7087441b516995222a9a8b3c5772041405e41f842b0f9a3fd446d90169e0b20dc24086ef1bae3c148054e1f907e3b04700860f1c3d459675b8e010c4a1bca8b1c83f08523fd48a08d89118213128b0cf4d1b76406a8afc1f1112607da8aec42b1fea362c7bf515ba00e231c7fb5159907e1f243099157a032361483551558852139426251539d6e38043069074a2a3211c3e4874f2255453e41b84e308f2402a8a6c84922970eec80651499086184c3fe8d54a28f1cb4216914588e6177425f51438796214a7c2c3c71f0945066c48d85098144fe271846f098544ae423911f225544f642383771072148c3ea9022a27739841258842a2731c743958f4aa26f40cc4459030a07320e481c8887207544d62118e7ea2673b2c88f9131884e4262897c109024a418a884c84308da1ff4884512d8a8a3cea884c8430c264422895c8472036408c30791298a423802893d0231bbe3d32892c71b0e4a3d2a891c7530eaa37f2890c6092101428630390a0a23b1d4c88e511f8f261e54700509590720634022909499bf20ec66f8ec8a23b182c8504ffd86223ff288dc84907763e0a88cc8430776020c8414f3d9e7a212288bc83f0082443288ac24320e1444e0919062a2230c7c18e8dfaa21f06240c68dfea21b20fc124837f20a9442e885872305de210a885c729107d39867308615107d4426421871f1aa9441e35082b7107d44166128c38a207309461a4d7598322fd46ba510197a22f9287fcba9178543f65d48bbca1f72e0c5cc50f99f7a2db287bcb5716d93efe5ab8b729f833f047df50af95722b3285bcab915a53a768568aa29d372a345514e97951a2aa2741ce8314fd389e7138a5ca16b290c52e50bb9c4e295a85fca4314ad42f685e90bf17a542f685c90bd177d42e685c90bb175542e67f190b917353f8e72a8fe3170939567de8e5516dd3ef67de90b51d2e3a6c58f4fbd9f7a2d6285ad0b51d3a42dc57250b5a16642d456750b3a16242cc55d50b1a15a42c455250ada15a42bc54750ad9d0642b45404e839d163a0c5364e8b9c4e3a2c52c4e279d26389c52250f59992331c70180571dc200d2763d0ab05fd384e2eb8e131d8d3e9e160869d0d3e0afc7d350f390561eaa878c82b088d3be6414861c9cef20a42be4f87873a013273dc3d904b53a467488e7a9f673a444e78fb31f0e279a749ce911d2639dc4e84f079e0e3be2860d0c11df1431678390c4a1df430486250ed987e3142875cc41189d43a661f8c4ea1cf307c61850e5983e30ba871cbed1c5143865e48bdea1bf2f2c5ee50dd97922f7286dcba1176d43665bc8b8ea1af2dec5c750d596f62e42869ce8516c5394e56c8e52a1a32b6c72950cf95622b12866caaf1589432e5588ac69d132a1c54c4fc39f8629e2743cfc314ed39ee4e78e929d233a4473d89a69d23268c4dd4ea3993e3a8a74ccc9f194543268648a609c6b432452f4fc3a1923f0c5314e959d2a291a864d0c91c6a3a647488e871d12283a864ce951495431e74a8a489d4732847514f25992a3c9277ccc851df143166418ef89ff332047fc50c398fe3fe2783cc5d1e0d430662d8f069f8b31647e24f7d98ae3f12739cc551ce538a65fd8e289ceb2fe473a4f5997ee3d647be8c029eb33d6460750bf977642f65d390bb972e42e65c08fe396d639567de8b549d0b2c947424e8d96463a32747cb211d1d3efe58e8e969f7b3a6c7de8fbf163639545954fbf9f7e2ce27decfbd168d394e5758e529d432ba47504e9f95ce3a7a7e0cae31d393a6e85b8e9b1f822b847f18af09f833f0457f50b7959642d655b90b3954242c654590af94fa42b65348e8394aa3a2e7138a409d2727947d94e279f0e389c7498e8b140e278c7414e279c4e28ca7c3c9cd1cef268c4db4e79926e39e27ddc9351cf13a8e7518fbb1cee32aa7ddcfbb19653a8e7518f871cee32a27c3cfbb19613c1e7838c711f0e319a783cf0718f53f167e28c6f1f0e31927e2cf0718f139ce7398c6d1f0e318a739cf0718ed38a67148f7d180d38a67ac8c129ceb39d47be8c049ceb3d646084d759aea3df46004d759eb23032742ce851aea39545994d759f7e2d02742cfbd169d3a367468e851caa2cc2742cfbf167d) (ReplayFast.packedGroup 6 0x1d843ad900ca0a7016482952cb8706386a964c20703fe214a963c83f0f9a10b480c5115a22a37ea962c42d085e4152961d1cd1c014b0641c842124794afe3c986290f094af66b9915ea577403482b92b2a573410c8248ef31b66407295bc20503654ad67688dfca5670c5418b8dfaa5631d846fd8f11062e211c7408f9aa55f20ec02d83971d920674956c19910a53b466b08d5d0afe3b42955c0b7017237ea8fed1fd21c9340e1738852a53b4a747f588429e573cac41d4ffb906e3fec4368f0a99ff33fc68181b29eb32f54919d23317ce3d6289bccdb19a620f47ad808d226d4aa65328f0914cd4a9e532819d14cd4a9607584eb106d3d9641b805b1ec9342e6848d0d036534166828d0b0365364666d8cd3107a08746c852a3898622ec26252a1a2161c84393884320c2092441f529f8d9a1b3c7a6529d979a0b945e7529b93c2277c075921b106d3e266828f88a30f2f148c38e74a533448c3029080a52f35f470052959afe3802949c8411fbe20fa948cb7d114e2dfa880d1011f753cce32c8f32a51f016c8084f899a1606c269fcd3f1f1237fa931c83b02aa498a946c839207621a481a51d5a45e02ec8ea4e5d8fba397293cc4a308d2160493c528b828e052c6fd5289907210b42f0901ca50f34fc6ff5285835e341c0da5283907a2a747f69281954e2af2908c839085a484293fcc4b1ef93ede7db883aa4fb06340ba4d559aaa210a7adc1d31eb549ee35a86b91bf949e635c847f201149de5598ab51fd2172442a5071858608fc13790709fc32b0c7f08a9d154d49d60fc887903e149ce88f8788a4e317747b8526f847e0a6a936cdfb1e6a414a935c4211cfd49a68da919d1c013dc6393842d098135d688587271ae93e766218c451f3a3dc2912cab3244a2ad27edc83f1fb622748134fd5a2161c9c390883f1faa210a933c19f0342214a92ac3611bfe1e9492a52659db630aa931c38d1c9d498644e905ca4bf11c4700525d9de21ba2730c7370dd144ee89d8e61107d496e0918fb8a4b3016c7a84fd99e1e3bd47ec86330f01495e08681aea4ab382c70052538c5e4202819c83d205e21d48195251a3ea3802927c05b106d493641d905110d63f4a925c1092493083c0d75247821a4192890c65322413de639b8f78a48b08a47274de182220d641a04d019cae3404807515796ce21045c38b891fbe2d4c87b506ba0d6455c6f08e009a83138c6a05243906e3fdc4628fc6a48306bc68f81b2a47f041408e9062a47b20e429187cb20393bf642483b51df93cae02f8f2b108148ee1239046a46f20e408a80410296400a91cc84924720c8c91b523990920eec84852379d4e446a6bac83f209e229481450e38776420a8b9c83b0242062482850739c1e38028f0c84323c241ca7f9cff322e543067f990c0a3fb47f48714fbb9f7647f46ba4e739fe639ca7acd1fd1eb1431e73c90c69f8346447e04fbd9cf246448c28fbd16e53a3e8c88e8ea16739e48c290b315a53a368c88e8ca1a746448694e359cf238d274ace791d29389e8c28e791c4d432673c90c8a17346148c88e7921722ef272ace792322461472a50f9a30a39e48c890f89d3b39e48c28e9ca16339e48c290b09fc7461473c91911fc62e6285dd1851cf242ea91ad1851cf242cc5664e839cf246147414e8b9cf246147454e939cf246147494e919cf2461474850ad9cf246148568aa89d133a1c74450ef9fe643ba783cff31e0d43167f990c49f8b3fcc7e24f7d9fe63df2873cfbb21cd43967dd90e49ceb47f473a4e29a3fa2fbc71452339f76306a76dcfbb183939867308edb108548c68018ced206948be0a781531bf548b64238dff1e9e091c821522b825240ba914c15b02ba37ea913cf6d158148962e785cd1c0146663169198a44720e484288cf1efd3e9e5be8fa716fd35563908d54a4432acc0f58ab4a43f11ec376521d840a425a90dc9e109d6277a90cc155242f086c0fc52158dfa3654377521390721084908c5dd2039483e10e80af03ed48368c28e7914a63a0a905c2b10566214a904cea504a64052903c433083e39fa8dcc3c3237148167f78b7124072d445ad520194ca46ac2b988389f872e1c5c48fef16a243da7eed08911ae3f728fdc64f0f8547fe3198d589d0f39e474391ff14a2464c8fd8fc2a3ff38d47e15193a35628f27ddcc150ec2305a73cca031de628128c2d1851cf210bc7dd51859072461473c84311f75461641f8fbb009239e28c8d191108646148c9883ea3fb2fcc8e48bf0a3f73a548645153a2a6210a71ec83f084a38f46ed8ff4a3f305341c4836e9bab37546f086f0a3ef0ba41788852a2e302bc8b851f58c02188c84051f393c203a44ef51f1895212ac6fe51ef9bc2375437551ed9bba1bb2768cdfd1d8614ac7684dd39bba374c37951eb9bc2375437951e9a21641328f3d00b1af638da8aac4e5085245548f2c8c10981478e27384e910a935562398d54a3c3230c6cf4f15906e380421b8f14a3bf20dc271847720154776672804f20a5476e1c5836ea3371f248cd4f0d8bba10b478651d98c621e328ebc15523ab08840f851d38fa647466d988469bdf1f5c6f7878aa39f20e421687cd1d0236da8e6cff51bb640628e5c83b00b220ec1c9812902a6393a838c25520e147268e4873105de20fa8e4c72f1085471e6c48d850979471641b84811e45)) (q (ReplayFast.packedGroup 6 0x1cdc826530d8c624c328d9cded23654c363a0848110164c32861d0c31e4139e647391858e421aac98c519190920eac1e590909f770eac1d78852a633127c719c73b20994e8e9d18e3314f64c647dd9191230a39e485e8be4a41b29ec719920ca74b4e947f950fba74643ea7deca7b1c664c647de50b39c6629ec85950dba746436a7b1d3a31ec5389e7198e26a1734e8c7198a7b263242e287cce3314f643e274ece3314f63a72858ce3314f642c285dce33217548d67198a7b24693a0e7198a7b1d053a2e7198e8a9d2338cc7484e6d94f639b2856ca7b1c6642b2744ca7b1d113a1e53d8e87150e2a6a792d3a51e493c869d28f20a7934e8c5ce53c794f62a129e2ca7b15054f0e9d18b9ea2931cb48a453c1822a0edc1a053bf9d8614ac3c0507590821d0421c90789bb7471c75b8e011bb641d29dec80b0e9e18c43c5516f8b6a45ba9ddc825108943d602090f4a773023480851c9a39241529dbc10b20c53f8e08a83b720c9395653d93a31c66395487d93a71fc54ed67b68a9ca7672afc5448e9aa763078c42950b7a16e3a7a9d7cf2b1c9d413e451904ea75b04349a553ab8f964d9a6a1cd431a4a37fa9d4c83f06fe413a9d3cb6725222da29d2cc8f101a32429d1cb93108a1aec5ca4fe1955a3f8292cd25910814e8626188bd098d4e7e2dd81dd10794e760f581e71bfd4e6e0859112a44f20f454f8aab244d441e5be910716fd4dbe424936f211d4e6612492b319c241529cbd26518754e5632e86631bf94e4e423879320354e468f1938f8bb63dc273ec847049239f29c6d0af1f814e2e217804910714e2610e92ab22bd4e1e87e9100a70b18a49c053839566076c55a53818dda23ac375537f9bfa49ec840537da07e214a9bdce33106e272490d8e8a9eb73d6c7c64e939d2638ce4cf89a11c6602ec41b534195262a9c9a05379a2be20e29bbd2e716e93e46421872d08e63e429bac6bb1df94dce32a865b1bf94dc642387c920354dbe4568f82a6db3a940f0920aa6d7044c0d84e939d263a4490d89caa6d3120437a536791ce1f0a84fd111213d4d963c388e30f1138b61018e2ca6c7131426192a300923f648015361894a44d27c7cb7d1f1e2dfa9afce9f157a2b42839cb7d20e62dfa9aecd231bfd48ee41c8203108e04548519231206a4a146918f4f247637fa9adc10b20c934268418d0920b53d160938f449d3f4c6474f4fc1a6323f02750d3191d41434698c90d09ca74c647294e55a632395287cd31921f13f8e98c8fe29b67211c1da830b2091474e8e98db3107d4d6610d81f0a6af3ae472e4e1b8762386a9aac3eb268d3ee667c8fb89ea7211439f8f52a6a71cb421684bea6a320dc02d918ca69f04541018083035d4d36423811306b241028d0cac11fc23fb48d0534b878606ba9a4c80b08fe4c329a3d21910f246029a2ca650aee299a9a1cb7d0d3e2dfa9a0cf6d15794cfe1d98e1aa67b0de48e9883ea6771e044778782a62f310c62287a7262d4ce65be8b7f1c56365a8a9cd6b1ade454a99bc8450e3e3daa92fd25f10854cd67088e00a6673adc97b847b1d994cc60e981b4a65f06d40d88fd91c4a12fa690cd2120914cb63728f469d534a8c25e8f5f1d514cae7ec8d7303f13aa67ec81f6a4bf497c75451e190861be48f053298c521e2a6c8c08d1b214c9e4208ea51e7d3dae42287371ed54c960eb81d110a54c8e0ab8ee4a05f38bc8175321908240544368e389b9f2df46e78b7ea63f21041c9805b2025390e7408e43107220ec1019096a2d745ac8af4db39b660e1442387cb10714c7640f8848a63713e427f8f68a6332b7c7ec8adca19343245298a5aa62f310c92a8c44a5cb4b943ee8840a62b361c700531389e213dc7004d29835e34a40d853118902479a8a5c8491d4e452a77dcefb10914c3e0c7818b10a54c3637488e90dd54c2e6ff8f5b010a34146858cff21254c269599062a11735cc10d908aa60f3fac5ea530599de488a981c2051e6a07ca793c7011e4d4c060da92851a463a9297fce25098d4bf641b848125fa3b2c7a5873524854bf641b85e309ce401a97dce491c9d4be604381aea3c318448f052f79d6e380431486f29f33357c7cc52c39b324b0a97ac1b510e606da7ccce811f314bce55981e715694bc60f9887d03f1432e3f9907ca19f433c8658ab3156a2aac54f889915394bbe95983b51e3136662608d99097d4bb610281fc9be73d346f99024a5d7043484f50e7906e27247198e909d1f2df45bf8fef0d4e20fa76dcd891afe3f1a95dd2bb10914ae695c88469c5338a476d50e59c52439274fce9f1d1d38d671a8a72a193432453a4edb9db6439a742cedb18593a3674691911d0a2d92974ce8d16c14b9e7468b5e9ceb2fac73a52e5872e20ea971c0bb094220da7afc0bb095e20da7ecc2130bc220e277bcef71fb14a6631192989b97372c3168f5f11a61e2a968c72d25a146663259198a27b0dcc89e512f828244ba850c6b121413b466b28ed0a0e30c7483850738d3a3e3c34f9072a4ab0d8c92a4e4185d6390288ec6b1223939c689d8e70a403480453350b5a18e42d2970cf4b1d9617642614fdd9fba20f296fc6690cce37f2947c83704424a3a96ec7cd23994b6e30987c920314b661be837b10a54b5e05b9056a5ab2124788900ca5a721241f5900ca5a311cc30987fd0dbd4b3e5f48e74a59b) (ReplayFast.packedGroup 6 0x485e0a19216a96339e44e554af8776021c0d954ada71a3efaa06c3c9281952ae0a19488a9532d4486d4da5901618c499d545195122a4474b94509cb32f1c5ec50db9f7e511c9e48fdf16d243da9d8ca8921624e349da9234a6db4db40ef920a9d6720f41148eb2a4bf35b46b3925e9f6b2acc55a8fb527613a36621879718894a667008eb720ed4c266669308a00f401c41b509f999a427a89ac651093644d26b1cd5f1ac64a62975c30d25d543468688e8c9ca7394c74650d3a1a2434a74cce5321a53c967928e98a7874f0c86d4fafa7862eca9e3d3c3176138d671a93c6a19343249e34ea195ae3a829e2ca7127894e269c4917ca7334e6441f4ddb9bb6210a95cd47125713f067e08848a93352644244dd99bb22102977d2ef10914c6698c8844a81f503c42453eb9ebe4faa9abc3d126ad493e39b884121561cec9278f0e9f33356c7cc539b862e4e6a8c2d185108945268a48842a6c319649b0512d8b061d54295912ca7673cac41a843c9cd73cac7355475a8ea4eca6a1cd0d1a8543d60a590f49f830eec7538f18a15f42bc7e053739d864dca8c7d2b3293141168228846a62727844ef9313231d454e25e91531f5d4f3e9e78c44a1f743dc87d8baea94f211ca538e01223e39646d29364a94f1e542939364a94b0edc80654a397b22ee45e254a1904a2112853c083214d527e29593daa853022ca1453b9a6ca1e2c4068f96a46b48d47e05031a0623e347179356a883510462152a5906e4a949dc4ff39fe641ea9a0cabd216d3d766218c450f4631147b4931b0f3a3d72a3ad47526813a7e5dc8bc0a0f73adc88f907b1c0142ce8598e9ea93b211438f949b8e7651eaa4cc3b51d4e4032a4bd11f0f15423641e852b0afe4232a4ac3b729274acc80654918e6e45da83ac8410c6241d28efc8370902202c8ef900b23ce447c9b2878b0a5218a46a0548f894612946fe548d90823a946ff82511de9522e6bb8dfca913080c0fc54878e9e211c1da8ea7259952166df8782a33f0edc8cf5373a6e650246fe5483a56640327f1d2b31fc552067368e96a8ff08748af50af9d3a3db4857547d908a1cec8f8947b908a239c826507b8c52184483d4e799cf22112a3ccfd920714f265c493c8a8ef2d6ca295475a8d62af2a39c9e101e2277aa38c8472092221c82150f5817243d2a37c22103f950964ef80f3284951b67079338a7134e240919464a8d73fb454f54698f92519e3a79366a8b7516c7e04fa5988631147b4836306c23e92989ce112625519605b80b92556042c9844dd98c4e37643c55463808a4ea2a30c7930c4e1e2a9cdc141273544a68948f92a8bf08a4807545d9d0a30ea737cf2b1cdd516e7fc90aea8b3128c2528ec2a08b41144569046a8af2d4c41f884116d23fbca05534396fa2dfc9a18ff2a8ab10dc9214d819b0212fa873d0e71d2645c44da51579e6a38fa948d3c92522455aa29cb71288d51469d98f6d157937666f18dd8a89f2b54750528787da4bc29e0c30b1e9e4f02678ccf1250d513653793c4a897051c7a25449908e0c2c7f15447970e4f2272dce5b223d510e55e9442a88b19ac422504b855e412aa21cb7115a23a7c5ad5441a83e3112a1fc5290f2a14842da9058a87b06c444281b29e4339b45494ff99cda3a6a803c477200d39ce7398ff91e4150ee5ae8b70a8732e1c9e48baca86f2df415c8b7e9f873f0c9e453718c264dc2946c8390406050c9465435a7be38449345433a46e4aca9d9ca93276548de41c8203246d50c67088fb0a7672a749418aa7276550be5e08f58a85b2b4474f542b9cda2a4c553542980f6415aa13c9b5106e272490d8e9ca84b03d442951b1a3624f22a11c847076e04541bf92b320c950863b0874f274b211c1bf8fe2a2f343a493291792749507e1b083631bfd50763a78f94a83710a47fa541998861e5c6225417908e1ff48a854158a521e9c3c1533f842a0bcc99f5247908e0edc92354138ff61fd442a50f9a1f2395487d94119fde2d427f1cfe3108d503e1e5940d875a4242a05d0f721f550263039252a80f15fc2c08dfca0eb3bb483a54059a0237fa9cfcab3273e2ad29fbc62927ed4fb69f69405094e2112a02c36b27da4b8ca0291d7107550169f68837093e2112a01cd870979500641b87410902402a9ffce111a814ff60468dfea7f7043483151bb8c4646ea9f1c46b1d014f869f093e2a7f320e421687cd1b6d4fde3d28782a7db4fb442253f5843207fc0fc521f8dfa487a9f9c7a726c94fc641c87950a3e4d946d88e44a7df35cc93a53eda7da1c8441d838d217a21029f6c66110820e3441d53eb894e127c8be8836a7d3211433093e78e7e41329f1d3e31e2936066c084c2a3632da4420883f16a63fbc8d853e59d6e11c47a3514988e645227e1cb6910822d745b88fc2a7c735ac6b78dd09e2b477c78a53e19ad235b46e85393908e18449c94eaba3c2497a6eccdd91d55401e6b78d6d1a82401c45f91dea7bf2acc9ce8ab49ba3447c3c58dd10c4e14a470053dd8212418a9edc80b1cb94f662948dd0a7af38347004f3b8a563cea8e4d3a12392130a801d2a3098a10c480153d58872490a9e9c201042e07e29e8d0f921f54f3e3ce87a310a94efe9df8dfca79b129421184be9d57210475588bf20cd4f2e100821903f144d621c91349aab182c6aa4ff38d3a380285ec8450d56)))) (q (q (q (ReplayFast.packedGroup 6 0x2102a4ad495109156362ea958caaf33594abc4d5b9ab641d29d1c7532745553e3ee954ea937526c4225537aa6e211aa85ccc92a153f261388fc8a7cf4f9c422540da81a212292fcd6f24bd50263569408a61333249844f6190923d84847552ba15654aa9cec5c72739427e664909ea2eb45d45e655a199ae334c8db559f99ba33648db5379a646086c9bc500389863f64801559da22637eaacdd2e520794de63e188250f964de27e8c847022a0dfc7e854a9a95220fa73ace7517aa2f5c7f58ba521f955f6abe88429ba7374c70051bf901646faaccce0f2009565e3f887f710a956562a98555097d4d767e98ce926b9496e41e821b24b540564208ef510de40527a0c7cb1e81564e7ec85d503ed564669d8e38ab1f020c0d7558d9fb24862abcc8391d021f34abc558b9ade55faa45cdab291556262bb8f7eab0f44ec8415175979e4a748ba55859c5e498aac1d1b7276156064208b6921f155fe41b8d411c0211e47e34e7b9cf60c02abec23f210555ee0298ec8aaf3145c9084e1f810a06c2a0dc83f1d82193ca0d8e1eaaef062c0cc8e44aaeb37fc887819b1c8955ce79591c4a16f063485b507590821f7483a4ce99fa633a47275571912240f2ab7ce2f1c9d55b63e587c91072011c41f502d90820e4c02d902d263d3fce7f988409eb73d6c41e556ba556460aab4c737100618c435b8df8aacf3a94a8380852879369e1018da69ab321048558d5910de3bd28e8c7d523a155960a7810d22254be610283bb25f136ee1dd92409b7f36fc6dd8e44aac70fb440f900caac31c0c3858854a8c720fc15a9462a747182492951b5a9be46d49c651558e4e455285cd0b922024e8caafcfeb17493b7e4238dff048e3b7aaaed0ad28593c2e39b8f72a4bb4974785555b97ae48caaacc73b1d9d555e6ff8ea504a64c82aaac08324c1554e7959078a4cf499c81b535ba6b6211a723cd091c8d554641e85e51fb954eea9d8848aa9f21049728e49202640b6451902caa9b20fc3098d57907e1f246ab4f4d8ec24acc7a6554b810a342c16b5549828620eaaa3cdfb1dc2414e9179052a4c3210c930905ea3432a449138aad2341551623987210985341e42087370cc218c483c4d0d9a1a341c82f53ab9c464eaaa4dc49f293551d60ca883aa6e34dc442350ad9d26431c52d944d152642b4a3a8e6caa8710b43e885689fef21241db830b2019396e41b911f1cb610dc7fb546ba16251aa91aca9f24694f3e9e78c42a8bf20dc047945ea49301fc924554188e254e2884c8430d664422a88ccc71d4e020c82b54d38e76534a8dbca6514ce20ec8db95109c7b38f4700553f903e212285bc19b1efd4ed642086310e8241e2859c1a925e1514642483eb2299483e102920e9cdb3a4c8638a5b289a42fc7369451151242c485993b5216d47e61bb91f89d7320dc75c83d1107a1204a8f553da5e64c4a6cbcd9704a640b2a9dc3d11dd554e6396842d097954de0898359208554d67178786a6a711ac9a95533a68a3e92836c57720d9492608a9248aa6310b47bf4d97857a365a9b9c10d1bf53abe75793729a433484832552fa3523b2269bcf0f1a6e404aa96cef1270154ae3198685202554266b99508aa531ceca8f536d908e1f2c3a7936caa4f3d8c86e55259b1a3a92a91c35318654cfe1f2933eaa43211c28c87551e99541e15782b52a0d547e8f38f049c5746b49a28e00a6db211c28f87951f25541ea83936c9fcf016c7f35437904a21128aed15d107d436ea2390db286e38ac9ef938c9d471d4c751551d8a3245eaa8dc83f26a610b47b884711b6e3dfc8e69314a9ff1beca7f55199016487aa8bce2f26c95456240883c9e83211c88f902327263d02a89d2131bf934ae6958dfa9e531cb42168f28aa2306546ff4eb184523ac2a87c0531e1d53fe37b8eb7085653faa86c19310a537566ea8e00aa17041c08d9308aa1338bc727550783d207946ff55059e220dbaa81d1932899540621390991b0e488a899d1331d9611c495154ff99de3dfaa7ec8470a3e1e5481254fb8c6638e2a7cd2071bf937066da8dc1211153de23e86e89cb71e3c3c88e5aa9eb3cac02d8e36a9e718cc3188e38a64f18cc993522b907a0f449155281a50250b27e4c3771f914cfe1ba933e9f6742d47d993c4a5db0fac057815504424bb2a78cabd1d414e762e2933527393f8e7f18846a9df1e2c4698786a9774b9ca5d53f38a524fcaa76cd0b1bfd53ae4058631277d3e464748f90a9d32e2c9e151dfa3be20daa73c9b5106e2724a13921b29c553969719006a9c74e347f693b0a9bf4ec474e94dea9c33f7c5a954df9fda4e32a6ec52920b1535e41c820329ad536e309867ca9b302dc8af54d7822a40d2a6ad3391c1a373aa69c4810ddd53464208b691fde514a94cc4712531533e70593de9b3f211439093eb2179477e3a091dea84b50944f0546ba16e51ac8594d9d9b3a41ac6cf54cd97aa39d2a5fc0af297d46d68da8fb0a9974ba45ba546da8da373a9eec14927b953264f08dad13bd436e5b4884116ba436c5b88b511fde511aa63c51b1e9953160a68e2d10fa52229f3c49f27cd3a8e30592529e4b3c94751546f84064aaca3754c3906e1cec8ef5283a50650b2a60c8af201952fe105814328dd52f674890bea9772dd4a5ccb8b278d52de5dc90fca96b023c82b5477a8ee2eb2a59c7fd1d55) (ReplayFast.packedGroup 6 0x538e85894e2aa233334a8856619c924b9441d903d11224bea8bfd06722fd48d6abe8dfaa497021c1dd924aa4bb395c855925c9c3b08ac17b8e1ca48f0c5c92354e3a9c648d2b2fcd252085597641b805b28bd3f9694d94731fca3ec2983d0ff260d596e4248ea7229959662ed9086acaf51148265655820a046c1919062ac7b58f4424565389021cec37454b7974a43fca5b5651815e475a833d06720f1593e2168d98a52346ac41d54d1a9a24a44a234d9d9c5e049409193db107945868b08d9ca1ef3d7c25381f0a793511c9e493a721ed58deb1b8842ac9b4e34ad093452869491641d805b07264912b25cdfb0082551ab05c7332c153e6e3a78f9aabe720ec11095f303e13aee424847b1e4e4e0440688011d763dcc35d86ab1f060eec421536990164da2b24c78f20fd33ae421808319d5591e3f594c0a39309c40aa91c89e5f016c7974f459e8a37ea8f2d1e50989429e05b90a6ac8b20344018f60a0e727844ef929b09fa41cab21c5c503b220f2b20c83b00b6498a722c8390f963912b1fc83f0e5a4b72933c04524cd55c6ab88e4ea0270d24809563d863257c2b1dcb691082435486c941125cd58e61238dfea0270d2c809563785da55f296dd2db107d3bbe0a18eeeac6b4684a274da38f9218246d15633a45e4d62b18c6ab0d76210c1dd8eeb9f0622c4775562f9de23c6a68fc839021e347c0da53158e424c52b16cd99223d57ce41d95f3255558ae317937eab3356648ba5561aac22f32730c6311cc1386e10683e70706386a88cc843058a4462897c31f225d435e1db830b2121435686a90d7274e2dd285fce93217d491641d8129248958a6423860f0f26406ab13d27b2c0158969728e491d91588e52d944ca037406c42356218cd23e6272fcd411cbd587e10281f6ac3b1e144788782a5bb20fc21692dca58720fc32b8839107e1f34961561b8e6e18ac37456198c4218149bf56178e4242f2b0acaab158154c63e69530ac2751cca1a545385ca534aab6c7c92ad93f7e4208b671fbe514a99bc8451ebe1aac99b52c3907e1c9c21693f922ba4b0ab08cf111f9157169a295c49cdb294c41d8839147e39b2ad9c3492b65583e3b08e2f069a1e12b06d11f29dd582e38e947aac131e4c3ca8f14a06b20dc23c900b1b421baab03c6ab2c0e210a827c825108955b6ab691d3209e20fa68fcd1f1a4640d2b03c6b70d7645326c8cd91107958164208255263d44f689e883aac0720944225601908a1c9c7b555d9abb220e2affcdf91c01419e6bf9066aa531204a9455fd89021cec6eb55fb8e7646faafcc73b108957de29487950e9e1e12afac83b2be7016c41d8125227b0e4c727504fa09e44f2a7bc6b929ed57c642483d11ec14b2e1e092caa51f06442b78838ab4b37f479995a49a0b2f3416d8bcea4133cac7179262aa1f210475283932a1e482267fccff1a0a4a3aaf7c0b91d4d4a3666e8cd91072043c887928cabdb4a340c688389c3b0e5470e5577aaee4c3c429819d1c8957ae97294f2abab0abcaea513da3a655b482a557d9086021c1dd957ca037406c4689024a67b4cf489e912b107d456e8ad883699fb211c27184e523c61fcc8a852fba5ca4bea76cc1d31db14e66421883f049222b49cc8cfd2bd333d48415561aac22f3aaf3c2af056a4c2a736d1ab1cd94cc60899330a86720e41bf88ad269e50ca69acd3519ce37eaaf2c32b1885578e41288449dcf1cb477355e18fa2148c90855dfa2ba38029bac845230a1c9c4219375263157761b991daabb7065c429510d907e0bb4023910ca3930dcc1c6836e9a2f347468b8fd2a7434e848e4557b90760634abd53ed86e64fb41b755d9885a4072801c80d100e42429ffd3ff1bfd4d8e9b19003107d49f6022927cabaf14a4a8f5463907e0924a315225a71a4e7c91255d5848a40a2a62c3eb29894fbe406880326dd3ca6794883eaa73451c2ee8473119654e2912cfed244a20f470593831bfd5546aa893ef1fb951f6422871f28f950263ae9408aba7030c0609082aba3203484855cf88f61bf437a50e7a19238d474a90c714a2439c51e55cd901618c43c15053816a00fc8294fd390763f4c4378f16ab971f74aa782f710815566240880b2ab157267408ec326cd571e42483cf10920fa484855c5a35a4f5c8db55c38a92388c9ac883aab8337f4315937eab7f40147059174ab7b3adc31286ab1e1556ee40688071ec1569693d93a29b77021c6dd505780fa022c82b4eb586ee3ad4ad2506991ba41a2adcc77b1865449e42385230f96449aa9dc849076a0c2ca9d5209a41237faadbd22f1dc956d620f84351cfd38deacf8fa6aa2b20dc6b9821b2a2a38daad9c34d1c9d56c67179262ab5f11ec79386f4ab5b48cca5bd4b717ad530642494c11f0556ae7e7956124c156a606289b4a9b71cb421687d129b5569e98d93ce9df7203477d5315a132366498a53a1898e4e849c5d38b107d46e610791b8ab4b05148ed4e1f8786387aad1c847269a227ca9b54a5a94a212283acf6d233a20f2851c3b721454a666b78d671ada4a629bcd18126f138d671a8a6521923a5451f8a3d112e299a856c83d101e0f5a818d2e30179398e41c842f1cc553fea7f8838aa37546c41c546ba8d639b2a80d501107151be0a1946e9d5b3ab48184e839d0642b2829cccb20a55576741955ca2bb457441c50dba1b6)) (q (ReplayFast.packedGroup 6 0x46b49a29334ad274354b498faea8db278428189dea20f2a7441e8fc3288e441ca6f8d6d28d93b7e83994dea69b211c1db934d1dbd5bc60288f6eaddf2d9c42094cb2dcd53465ae8b7129a14d3642383b726994f46a7093d0addb2ad4b218ab299bb337466d9338add7359c6b48dce9ae335bc6b88dceadd3334c66a9338adcf52e4a7096caaa07540c7495335a66a46da9d4cb5129523efc7d7546da53651b28bcd2cf18fa45e275ac3191d6959263eb87c52c915246a488840a21b20fc02382ed0492443445193a89af335f46bc9222adcb398c55353bd8fba4ef28a4c80b08fe45228e1d1c320155a6641c8a3d235a5a62b13d62710895b8e9e48bacacef296cb3b54859b625212b70c82510895abe54f96af10793e5e76690a91f2d36d631887dd0f1636d472e4e63a16a464c79053ed861e4fb27c3cf871cc54e0e84d92272dba46ac51e90b527053e7e8b78f9ead135a0cb444f41908e1d3c7a056b390125acab6fc82510895b767909382adb72a9cb5656d99c1e06542bd56d7974a52e27cfcf9f1c015aeea238faeab0f3d0c9c04f85a0363e14ac351079082511c7e191072d75520e42483b529053f561a38db2a5ff4bfc7ea4e9d9d3a4d02b60d6c120095986b0e8e2f2cc1342612483b51a115b5642182ed01025ac2b69ce251fa95b46a659204ad9f2f341718bcead9b46b47d85533ab4254cab65cb5b2d6d5a5641e8b5326ee5a54b568b5aad9335f46bc8f7ea84b2994533819d2849576e5e68bcf2b320b8c16d95daad5f3c84b5756c79e425202b62c2df236d5b0e2ce859f0dd15b062b69560a92f37e4a4b56b38ffe3c226bdcd7b2d655afe6be8d7920415af63db9364aae304a41c99570ad773ec4a6f56b98fe6408ab5bd66d2d2941ae6d0906aad175a2c41c56b58b4a168499d54bb9fde52eab45c5232d15531e42387fd0d6638c47c094c6a6b70c5c9ad5121a4f24482b59cd79098d416e4218249076a416ab58c84304920ed484153c7869e0d54ab85049908e4acc8244e379d364e345a9883f281638dc72a545b907a2a7c7b6945aa6374c6c7b48501279d3daeb528f6aa40b52e490293c6ad5f2a9cb56cf6d26bd48ce544967ea60f4c1c91956ab879a0f2442956a9a9a252a2b53c8410c5a419a871c08721c53ac6758883cad4b1aec4224d078fba341ab51d29b236d40de0c68053206d577e8738a89234158fe41c963f2bbd59ae5ad966aa24337f493d862f22415a86b29883cad3f13f423784bca3b705548ed569d8e8246faa5bcb5d1f7d5a16b428840a60f4c1ca5b5293a2164132aead5d5107d3e3e1c9967aa687502c386946cac8f3e14b234f5b816e50a29fec83d27fa3d6a84ac839028a0ddc84a4dcf9b9e4d0c41f8fef10814ce699c8f8f25255a6ea74969327855a66a5e8ff8a6d7074c9b55697ab8a3fe2b4ad4b9278e5a4e9d38b70ad233a6c9c6568f9c4a4a8a799c83f1e663b9c6fe568d8e4e4c6273ecef30a46211c1da8e7cad1720e43e895d8a71710c49c553c58ec20c2ca4f4e939d264f1452990be9b7b36f476f5571aae220ea87dd0fb17815a267c287eb1f055a1eae18f9aad0b1cdc8bf5683901a0f443c5568187960f3c905567fa9024d7ca16967d9eda4a02b3dc83b00b6088468c4da7947a369c54e5679906e272490d90baacef51348c98e90aceb3fe48c98e9aac8320ec11096409fcf3f9ca7a5673a89e58eab38ceb72701489ea359226ac6b21241f595f0a0fb41f438487051c01452635c8e60a5032a747fc4f378dee3f3c79b856b20b1410e41f842d0e4e3fd2820d041113e410a9c1c83d153e3db455394f09f4f2d4c41f94b9278e3e9c5b8959f27062d6c79092809d233a449e28a5329793e467c88842a52342d4790929114793e4630987fd1f224522744ce892c69599e74b946b219e439cb33566f9d2e51ac86792272ccd389e84d8e26a78f2e349e34faf971a3eba9e1cb8d278543565c58faea5d34ba486a566da5d22dda973d2e721a959ae9738b769d432afc750542d957e50b271ace3515293a1e71a8e86a193432454a546ba1922a5a74bd0c91d0d48369068e969d37483474d50b5a41a2a4a749ce932169431e74990c69d233a4485a5619ac3237f27a2d28b1e8958c6b188848abbb0c24aee55c1a72a5702741ce8328d559560a89654ac17582c4224f2f9e5e20eaabcc81b1089519e3ee9466ac2f585c422561b8d6a586a86bd0d710913b6676c883c9dcf3b9c41f4d5b862e4edaadecd712b79574640195d0aa2b0884a8a505384e6414a86dd0db2361368e6d1883e9dd73bac4244e1b85d6386aa7bc73b29ed502632a94089abb35746ad4d619ac255e2751c6ad1d45542e0a7950aa747194c35a93a2acd3207c4225635a19e58d2b33d44f1ca558d6b1a8e529f6719947d9509b9d22431a7d9c4391f31587eb0f8844accb20f454f8f6d2c29587e412961ea1cf20f454e8fed2c29587eb0f8e9521922b2474c90e72cca3ecc4228e911392209c907561fac3e209442250e79d0e2a5c867561fac3e431c8648a3d04162b2474c96651076485c4138844ac3f587c74889c921ce209442250e7a1ce2b2474c80af2cca087484d561f9d2227240578a3d0286294471a961f104a2112b0fcac91d32599410e961f104e2112b32ca9d107a3a1c86690cf1fda2a2454a5325879e4c92b31c20303e5) (ReplayFast.packedGroup 6 0x20fc82991711da60fb41059217107a202c2408143108a239c39d8ed10f9647ec7af80b303f255446b9852923e21ae435a8e81206a58447cd4e3f947e52f479092832d96438471f8f5f01662f848fe81f92aa235cc294852b2bae479c93d90052e3646248d892cf175a49945e08f59184e5bf4625970b1efa58446294e3fae1e050c71f5035a3ce1df43bc9381206a3c0c80d51fb87da38fab8ad7212e2a5c3c1f697210416485c8b88ed3107a202c2408143108a1cec3a787c923f63d7cb91962903f255446b985291a82402ab8ac8472e465c3c1f681431c7d5c8eb87884307da5c8410592172e4602cc05a8845103e4acc8a651fbae1e0fb40a18e3eae435c3c1f69721016a02cc8fd821b2e2a48d4b8797211072210c8fd8845103e0fb405980b504365c548c788470f9621e40fc81570a46484291ad235107d47eeb9080b3016a0fb4421972323f6211c76988392e4202d4059884307da5c8cb92883f23f60bb441e8ed11016120405788451ebe207440d873b0e9e148c3e5957d0a9649ecaac947b2bae534c74094071bce178c8048f4b1f0955f642188451072148c3e59725107e0bb4b9083ed2e4602cc057883d1da23d7cabe970f1da620f424088450e7648bc93a8d732bae484c93d51fb908621141da92b32ac55c9642183ed2e425c8c05980b5108a5c948fd8845274620e429187cd107a5c840578f5f1da65c9c2a58e81280e4492b93c8390f9a20e42919210ae4b211c1da92b32ac55c8e769883d09025c3c05980af108a3d7c39d96a50586575c9179722a24b1d3c41e848111ce207439d86b9201251ec8f495d71f0a178c89251fb9da620f4240970f2e4202cc05a80af108621147af83ed0e7647ec0a7922f1d4e54328fdd1fb2d4a575cb91cd7324e947ee05a80b32566210c1da9563108951f6b409028ae430fb4b878205212d54361da83152ac547c641e84810e7655648f895d7907a202caeb8fdc9f47178c2f48854ae2f1adc35d953aad473fe4b519674ae3b3b4c42087412e1e5c7441f864f1aba45dc42297171072082c7d183ed242d3e8e41e84812d3a202c7d1950cae2f3b4cb8787cd2e2e20f410d9355103e5c8442383ed2e2a51f405a93370166463c421547da6aa1f74991947d23f61d7c93d547da6aa086c3ee8ee526465c540a991fb0ebe1d74a43947d1085405e41f864f202d5b5624f9600ae174314b85571dae3a39e4769571dae1e5c7441e821b2daa20e40a183ed24e95b56b87971d107a4d5410d8841108a207cb90884707da086c42192752e2a054c75396d529055c863ee874f27560fb493a571f87da207caf8571d908221143308ed30e825c3c2408d5d0c621f748bb969d10165c5c93d906723de20e48b7820b211a0fb490b571b8e8212ac21c9514ae274e5c7749712ae333b94adb968702a60b0ca418846ae2f5a74768927aa9f347c4a7c5715829e49d29a1c3b52c8f3a9ca6055cf8c621cdcae750fba71a43ec7ac4e63a45e49d2b81d0ef1eb25c0a6c2cd851cc556e661995b92c8e408a825ce4720953b4e42288272e1e20dc11080af1da5544e93c95129c8f0b6416e8852ae1b1bcc9c090ab2e1947463e587cd23a2391aaadc7172b6952a65a8883f29522eb45e096f9259e38a487490ef1e4a430c7be8c4b28ba3d64aad8bcf253a4d0c87e5713a1d25c12b81d45d2e055c1e6119706ae23168c2d286e89b7b211c1bf8dbca4a349ec928570f904a2112b86cef126a15a76318969ca4ff464cb1156fb9846211c5e096f9259e5bec9cb8c2721da3d648778bcf1e4a1c34861931724fd5436846927aabb7576c705950ca37b43bc8de570ba1863c92713ce912326389ab84c70d26695c1e61396faa2f343748c491fd22f15c168779703989646f68de8f249e0f49fc86151bd9efa430ab7dcc23108e5bec8de8f7d21863c947839701a1da49947968c32adff309cb7d50eb96ce210486c94e125cd54365e68bcf22ea0b8c16d950ca207440c6244e859d0a43aab7ece851879499693290eaadf7499461e56f9978e2f6a870cbc521c143365e28bda9d2f3a5c86650cf9d2e433a743ce87219d43be63e90eea18b31f486250c398fa430a804ce252011481e2a59206a49b3f4c9264f859f263e12b15d62b1bf9414666f90509d7f5a9475f51298cba44a2b6cd6d9107534266848842a1c7438c4215571aae220ea7c7cf8f107558c635b9630a48f491c4235041a082211a906d0b524195bde41288449ab7051c6ad55bd9ad656f2829ccc720a55b46b6896eea16b3a4c85a5531aa6220e2b7ad3352ab951363ee91fa9bb3419c6ec8e009c4f389ca2656f39ec6437ab60d0050ad65b027efc83f16a23f7a8b3d1671c01341e6838840a2531cdc3158694aaa706447645051a0a23b247178d731fb9459e41c842b22cd3ace41e81291d6549369268f1725ca554a7c2cf8520455baeb759598a46b210c1768ea724695b6eb2294f69cc7362c810531b80a23c5a9add35b108d38761e78e1cab4f569c27d931aa74335049d05161894e15249614f818cae198441f91c91081429619190a4ad2f5a5c9c64fdf96b63f7a884c83f108e442442186130ffa1c7c3e48f81298e45829c3cba5270d3ebe7d79446aa07431c52d95032176398cb6d5393908e1ff49c9911f22513ebe83990ae9c7b19b480d5207907e1f349038e3ca66b))) (q (q (ReplayFast.packedGroup 6 0x3b849558e052232403c0f895930d5650247788157239e54c4a7f93150e2a1bba86acb5326ee53a4b9690d523624dac99854598e2a4cca66bc841056a335c4238845177221248e48c53106e08845f0805b1e1e4054972839528b2212442383b7016e02e4a4a92b31a5e42447698e691a2a3d546a483db2159516672b81f703e2564c07880ed01de081c0ab8f9d1bce1c9c21687cd098251649b34d259a4a06c2b2fd59f15123a4454889b52cfe294c85f4de796a62da442094cb240646c45ad8de6a65f20ec423950b02260edc97180b701724aac99792b30482597a9b5ca9d1da65974adb4ed3816e3b4c95553319d222a444da8aa726be50b4b768f029a7737fc423883b10824494422901910722ee442491c918a63fbc5b489b5218e2a248648ac9139628f47488e8921b24684a278a91106e08845f0805b1866523469d8d37232a34543e681f116a648bc0bb937728be299452994e9107a2a7485f91b52e5a59fc7e190d4a32b21047528847239220dc11083b700b6523469d8f0f25ca345480781f102ae48bc9b38cfb2599345642383b7016e02e4955922f256634549fd5019a24a212441b883b2032080c0a19286a033211441f8727224a212441d88370442211c1db884100b620e421690191a0258e467f92e3016e02e40f7810d1fb24acc6fd914b097e4b0c70493e31085406680c8f6d16d22d4456489b5218e2a2486489cb147a3a448d0944f26ee3e1474c963b152220fc41c842d108a1c9c8928849107620dc1108be1108e0edc420805b1866308c1f686570f9a206c40e972925ba410c6298bb9232a383c08981d326624dac9978fd91c4a3d7c75491c71f5a399a8cad33929d2465441f865710721c9c96e8b51159226d48638a89219228f474891a1289e4ddc54890d5288e2dc45ad935f241a3ec48d6967f14a642fa8cad0e123fa5cb4ad094731d1659fc5ad8b71288e379c8ca93172b4e462475492cf08e2465cb83572d9846211ca20917522f1406641d8837224a212442288392e52314c41f86570e4e4b741f68a89139628f47488a91153a2a9c41e8b6916a22b244da90c721924684a2793771f0a3a64b1d8be1108e30cc61190191c165ba4a39926929d23a2c74d935f271a2d6c7e193a916e22ee4b965019907620dc8928849108a20e4b948c53107e195c3e69043085a1c9c80c92dd07da2a244e58a3d1d222a4454e8aa7107a2da45a88ac9136a431c86491a1289e4ddc7c28e992c7608845f08c331082308c42394412e56383c9798fb126be3a6c9018b5b271a3f0c5dc8de6ae5720fc21688450e4e2d445648be116d24ce48ba94e917725caab97c3eb23ad5cb687091fd232a43eab95d179297243545d18ba5288e1b445b88ea916b63624934935eae530fb411081550f8243dc9438fd9258534ee4208ea51bfe34ec80a5125903e2112b1ccf8b1f124042a11c203108e04541db92b328464a147f8cff12c713456423810d1a2a4102b93cd1b20793fc642381131fe241026a7c207108654440418ef10362498437495071a9e53cc1c392c8a3930c3c8e44fe3908e0dfc1db8249269e3f8a7c2d0c9219d58464f089df1f621414b08500987da21228decbc1232a39648de4d2998863e741958d289bcf30cc611969321c245e48fe9194adf74c5c8bc5449a42a5502695d4c9217544c6ad391311f494d4e251935299ef211c10192f1233e051c0a5815f19ee34aca2451fb90920edc8fd934f040602e4978949305864a2a8cbd1971eb146566198bcd253a3fac8ca96faa80f210c7f58ba316a63efcb548bad1cb24b3cb838f5917722f02abec207241536a66d488489b7b211c18583b7022a080c6de53fda972481466e96e927be4d7a72ac9b5106e272472a4d91907a087466c8cdb1b22223c9fe4fd190723f444235679936a59e2901d4e92d363fbc90151b5951226d485f8ff9236936f69428dbca7cb4f94700571398665c4ab92cdb52d0948467659076aaa3211425396169e4752e48bc567da9e259f475054d1a9a22eb295ec8371c0255fc23c92e3257a3c8ab09d46d2c253ca6794883e9c3f075470f4d6ba8e6538a8dad1b51ad6554291ac2c3058a48a2794c7cd1e51395690d8e54adfb30a4b7e51f1a00a5b0428f8e44a99f4e34a6791f0a7a32d9c42093d11ca95c8e77492649e073ec474d570ba86a4e327e8d4331fa15c6e40f8844abaf176ca9856118a0e338a81ad47327bd47c69c6955124d257f44e5555195124e34b0994e2a3f721241e19663269e052c0a392b322955c76b8e8849103e2112b78c18d04425bc27efc8390bba54c2a68d4d11fbd38fe11095f4a21b2eb49678bc121995c5646a9084accf207c42451bda59e4e5c86f8f5923fa309c8768c37189a46f2b90d3972e0b314cb8254f59ae653d2b87c73f093e3c52769d2b32ac94c4639d9310a1f7308c8bc91891f4a4b3cad096e92e0e3fe4a2390faa10f178c8434e5b82aa4eaa8e1c7910f1e470c72d549d8d56527293fd27f1d25470e23b91c29efb314c7be571dae3a39e476954f9a5be3a04a7c55598d6a5562a49c3b529255c76769971d2e1e210c422873b174a2ee456483ed103e5c848d591710286082c4e49217213620f4240880b14a6588ca35966721ce513cb8a883f16a6443482992e7108e30847b18ee91c7e5c84b8e88432e2a4434423874f2e1e) (ReplayFast.packedGroup 6 0x4b34740963b26ee4d7c961909d14a63d8c9fe8b5b0bb6558485f917921ba2dc49e791fd0d4643ea70fc81f1089336666d8cd919a60f0c70f930b1de64a2286dcb69285a46bc86d4e519fb254c2b1fc83f10721f349fc963ea71f569c9c793ce9fd32acc55a8fe924d217247285613808a40da81ad0c7151243248d09615206a389a750c1430406211c08a837f24fa508a748ca8913963a445488a9d154e20f44da90c72192468441b94f11d42584c74d53319512272c7488a91154e20dc4da933126be50b470893df28e63a6a769c0b91da5406605c815303e1353ea3a903c9e47211441288411e46353c13782731076211c89288492392314c41b822115923fbc80c8bb905ea0bdc8558be1108a016c4e58b69136a431c54490c907da206c40e94ab107228f474891a11d12513c86c8d870d561c84a3d8f5f21ee47540fb8157029e081c0ff8f9d29fe379c7da89df253651cc06694412a222e8a6c3d12510920fb44208f231a9e09bc139883720320bd417b883b108e210c1248d87029e50a49178ea7050233aa777c2031ddd3ed65448e9115223a2c906967f26be4a9c7da54299e46211c4218249174a20ec8928849106e0884a558a3d1082406417a82f7076e053c0a98ea72cb6525405b9429010633ac85382eb153a34a49c24d4f907620dc110912510920fb4a558839108a211c41d8841224a2124791881d1036239c1f691c918a620dc1108ac91fde40645dc82f505ee42ac5f0805b139630cc5b48c23136a431c54490c9147a3a448d08e89289e43646a786ab1fd61c848268f5f21ee07dc0ab814f02a6081c0ff8f9d29fe2d4c6f3937729d2375a6a7ca3d224a21241f6883b1082211c79191c9106e088480c82f505ee42ac42283b700b6210c5d282491b0e055c0a781531d4e596ca8693ef292a4aaca14808319d6429c0fb959305d62a7469493851dc64b5c77987171a9d375e8bc94b917463a9cb9493ef292a3bc48538dd7153a4cc2a7fc849107620dc11095931fd626d48638a892192272c51e8e912342513c6298bb9108e0edc6198c23085a1f349fc8ee329fe3bcc7668a531de23bfc7c497291746454c7b184b11b2645e44f093352aba5b42b94c8491d4e5444a4a53859512272c7488a91154e21047918fef16d226d486390c915923a2486c91a1289e20ec423912510924724629883717722f84a2094731d3650b46f34d87908e092442483ed04420edc0f89287016e02e40ff949525660b0c75390911a2a491c6a492d8a5af211440e881b11ce0fb411083b70e4e10b43e6947b0d761ad435c96072a1a4b349f78e81062e427495581f12b2648bc7b88d991efe36dc04192d71b0e37147008ef12b564e12791d6e1107620dc110912510920fb47918845103a206c892884907da20fc32b883b106e0884393884120322ee417a82f72156272c619842d0f9a5ca43559409209a12947af84a31e66457cac98e431b7258fca7f91312a815ca6422883f0cae1c9c96e87cd085a207440d884907da26d48638a891f0a2d445648e99107608845f08b691082308c42390c910862e948fd8a3d2e523a4462991a1289e58ec9bb8f6324063d7c87b81f72b26055c10381ff1efe36dc8ae8f9d2d823ec469d91789e4752ac41c51319b2a3b3269dd20d27f9480e41f87cd085a0fb442287271b9a51ec35d86b92c0e543474083172556564c961544190823fbc5b48b53136a431c5448f852192272c74891a121a643647b1884728824494619944f26ee379ca5c92032e5947261f591c8a0335b848928849106e210441d8847203234ec08a837f21ea080c0a18f6724fa02dca11520395123a4454889b52b3e59fc52990be9a77210480c8fef16d226d48638a8921922b244e58a3d1d223a2486c91a1289e20e48928849107620dc1108be1108a211c1db805b1866308c1f691c9103620746298bb91a76334c94e929b24423404b1c8cff241a4b8c05b80b9021a3f649af94952996480c7538843174644c47914d3b908e20ec4209125108a406441c884907da2ee48e48c531fde2da44da90c71512432456489cb147a3a4474490d92342513c5488be1106e30cc6118d3b1c163354ad094731d1659fca65920319ae09cc137969304de382c1f68839106e088402d842d0f9a09f41418281248e4aac7708e5703e2564ca2f911901e2055c6db883d10161aaca2c9098ad272d4c8d88de716b65a4c6218c45262e2dc487087a720ea47f4adf936b21f534ee423883b108244944229019107221241f68bb92392314c7f78b69136a431c54490c91592272c51e8e911d1243648d0944f106e08845f083b700b6510469d81132a16597c6f38727085a4354997827d1dc20a0c8078cf31a4a411286ac847022620ec420884907da472441c883704420edc02d8727085a1f34997900f03e2564c0ab8f7f28ea435467d8cf3259a06c49b38d1b2b3543560a98849108e0edc9179495256609046978d2105163bd269dc847107621048928845203221241f68bb92392314c7f78b69136a431c54490c91592272c51e8e911d1243648d0944f17c220dc6198dff1c2234ec139826f21aa21041378273108e37fc123884907da0edc41b91950506202cae89247107a4acc955965ca32b20e4423884110920fb43e6842d103a206c41b822100b637fc7088247232a09bc1418281248e)) (q (ReplayFast.packedGroup 6 0x1f346e486b92b9140d681a8849107620dc11083ed2862050caf19488a86340d441b8fe3107e2114326883b108e50c4aa88fe3107e211c41d9035106e50c442287270c9a20e490187dd1e521f3430390bd094a128cae4520390924cdcb9754319086211439b883910920fb4110883f28621f743e69203094a128c87b8ec302ae4d9aa18c72702aa3bf487b8f6aa06b207c4225615939620dc4da90c7151243248d09615206a389cb7694309fc73f8c73c8fe919ca211c8cd884910764e7408a837f0406050c93e8dbca73b3fa441d8ce5106e3f8c42286ab0e422f844da90c71512432451e8e93234220e44208847233621248e48c5304423fac5dc830b076e3fbc7968b69184620941f6939d1592393486b8ba31d12513c54e90d926623d8cb6890dd22f246248fe9523259e0d148169707208242ac7ac8ef328f62f047af90f7175a564c0ab8ee32361466e40f8844aafb07fcabe4d4f8242353a672cce5107e3f8c7f4883b108e466c6998849108a1cb43558f229a6739e441b519b9fc639e48cd883b1fc63fa46728e0b106e088441f884725d62114424830b076e1cb43558d331e9e0fb44248157107e20e421687cd1dce211432b830b0e5a393486b9593107a20349a991cf28b2546a7a7c837044245841f681f099cb207c422519ba3363fa441d8fe31092211c18583b725d620fc3968841072621143558e79106e016c1108f23107233940ab86571a663d3c85583ed21ae564c40694492c7d339642286ab108e0c2c1db92eb107e1cb441b82212dc234cc1f681f09e470c2c1db92eb2dc23bbc699c84510824b8c955947b04aa558c8558d33263d466e40f88449fc7210c7f488471fc620ec975884510920c2c420919b1e460ad4124939d07da239c24f873b2cb6581c1398ce52d1a4a4c8144fe3903e211271cc84104aa09bc71c4f23908a3fa44238f2310920c2c41f86571fc65a3480496069fc7210c791939d1091410e41f86570f9a410a791c81f108940ee10181432075466e8cd8843108e3c8c7f18fe910920214422830b07860fb4b8f88e72122581c41e9319101a514c9504f23908a3fa4791884710860f0c8cd88490616568c420883b072648b4086934d00b2209c8a5519b903e2112791c83f1fc6210c7f488471e4621241859009229a5a9442287272935424e04281e905c2424aaabd55710813f8e4228fe3103e21227a7c83f108e34047a7919b0e4e195c9639043227654dc6cb4fe3a73a210a9a6c8470616210c1e195a3049221049a68ea51bfe094c71c8ee104fe44626cbc8411a02365c6ff5161907217548b0539d9fd2211c185883710760fb48929019104a211280cd2eb04424064b2d4fe99fd2212440f88449b9b5714a2d5391893e4e4442a520d951228f47498a91107248347458dcc9c83081c7204f23903e21127f4cfe91cf23c8a6e6d35f244237327f4cfe9108e210c12483ed076e210441d8845104a4e7408a820302860dfca448fe300824a140ba904700b209cc980817b2b22443a9cec847107621047918fe9273a210c5f083ed108a209456491c918a62ee45d28fef24362da44da90c71512432451e8e9323423a24a2790d91ec64ff47b695e5108e20ec4208f231fd24e744218fd127fa3db45d28fef16d226d48638a8921920fb44228825159228f47498e8921b23d8c8d0944f17c21cec473849f2392314c5dc921b18661f34b4692d70d6a1ae44e48e81241a294c66c935f2da246f47e193b12b42567cb9655e596a64ddca5c91bd23624d7c90689c921460b141618ed32c65428e1f683b7201a54348538317255658ca9feca89136a28f47498a91153a2a9c5d288411fd23fbc5b490c72192211c41d8843273a0fb4422882515923a2486c8f632342513c8e48c5317723c8c6198c2317c24ff45f08a89136a28f47498a91153a2a9c41e95591592431c86491a1289e1cec473881d1036127c6298fd117720fb442383b7243620ec61187272d1a4b5c35d96070d7227249668e811d364274a1696d121463dc49518fd90bb63894ab0934b2bca45e29fecb5326ee4ff48de91b126be5bb491092f320ea56fcb7d51bd984643848fe8c3323793736544967f26be40e683a9334a73b207c42256ebadd25baa9ffd2851a3e48c49ff9362a3f7511cb548cdd1ae257149d851bd975a46f2851cc2309ce569c70fd56122f13fa67918e791fd2387c7918843108e212441d83ed2dc24d3e42483b7269e428c0a18203107e47eca449663242e35cc971883d108a4c4440584810e4e1cec32b968d20161aec35a86b9292a380c6708dfd0a564224b21939d1a82063496e90389dcf20fc32a8ee69fd33fa473c8f229fd3211c791883f1c3e21241f68fe918a61efc9ba4fe990763fa410d8bb9174a210c41f8839108e21047918e1f10920fb43e68b51136a431c5448f85219228f474991a121a610b41db921b18662da4611884517c25b84393849f0e76206c40e86572d1a2b246e6920326ea1aec35c9607289e2724966950d1d0258ec9bb920d258642747b193fd1fb2176cab081f922f248bc621832b2b1d3fa654489b5147a3a4c5488a9d154e20f45dc8ba5107e20e442388411e46387c42483ed0f9a2d448638f852192468486983b718662da4611884517c25b84393849f1036207432b90432ab25a34564937525ba1aec35c944f1fd2) (ReplayFast.packedGroup 6 0x3f645a889b5218e2a247c290c9147a3a4c8d090d31592513c9738ba51ec6210c3a78ee9186657b43e8881d17724ea442286571fb21d3c41c87d10f821edc9f8971306da40d40fc88371ae61cec6a0914f252a456a9d4cc531076294c84b93a92902299cacf91ad0aa25354adf944d16d24ddca5c8e2322f220dc6108d4106625a3c9a55481936a42fc6298be10bb6177c7ec8b51218e2a247c290c91d2646848698ac9289e4b9c5d28f631fc63ba454894812cfe2d6cb6590e11c4620dc4e4921b1b9242c4a718b6921b652a45d68bcd1cb14ea6422914d2c0e0b0c162968d245e4ea272dc84110761f747b58e5b1f0640d40fc880d106e35cc10d873f27c220f272ccbc11cb25c0a711cc53250e02e405b8e23256642746108e1eae2721148a6960705860b14b469229275340d441b4daf907e36bc39388449b5f20e441f964f085a3f8c3a787d1108a355c82192c30c1e4504700911f1b5e1ed49b25039a44240e2b81d2cf21be38a48749702ad533ba46198b511f7e5aa49d490e122f247f47f59713174a443291bc321064648dab26ca89147a2a7474d883d107259349d855ed903e211291bd2292c074aac8be53c5903e2112b04c78f0f223e8cb0450359fb217549784fe390763f8c81a971b10924f14b018839108e0dfc08a83b7246e4a3410181432bda508c942919f24763fc467a8dff0ec207ec12387dd04364114318883d06c253ba7f8c847022a0edc9428ff127494f16423971b278a36a4424971907da3fdab8cd71b10920fb47f1884510765c6c9e288471b5220dc33097192d32210cb0b84a509463b0a6d4c83d10920fb46d45719ae324f14b8d884907da3fde42284811fc6211cb8d8849076e0c2c7fb90030d763982b8cc83b1fc65c6c9e2883713962124423830b076e21145f086612e322094b0b8ac907da558c40d881d25c6129425182211b5240648018cf723ae07c454e8a3d1c464cc47488fa118463fac5dc8ba3136a431c54490c91fc620945648e931d124ba47b190dd23fa314c423971b1b522a743558f7923321bec37b8b53299249dc5ad96cb1d364e34a035719908a20ecb8d93c5106e2124423884307da5a66424830b104a4062b51d38d2d463844b4c55c98f9a51328ccc7dd0f9a4664ae453c5908a20944da90c7151243249e296651f0a2b24a2790d1107620f410d8fe32e365c64b5b87dd108a19846298f6d153e2f846198849206a308c1f6881b103a52ac51e8e9315222a9c9af92e917724614b0b8feb1b3e20dc4e584a50946388c8518ec317464d9c7b187cd16a62d6cb6591bd22f23a2c6218c451f7e1e9cb089690ad6f212442283eb02aa19846cf5719908a20947f197191f66211424f921b136a431c54490c9278a59947c28ac9289e434441d883d04361f743308ba510863db454f8be1108e5c6c424903507da428ca5589c9177228f49068e9b25d24e347b18b5d2d6e52b4318884907da1f74330830f0f76472477d96072e4952b662991bd295a2d4cb1387cd0ebe151ca265719a78a3f8c3ee88450cc240d4421883d2e3620ec41b90a39092211c1f690a32e32211c124884906e65cbc77e92472bdd5c6616282c31da65c629e2d3c5108a3f8c7d987dd22925564a7553c5908a20947f193c5153a3454422866122921aacb0b880b1cc212942d396149a2b3f8c42288372e3640d468a883aac2b3b0c9ed53c5ae3621241f693c5107658544da90c715123e14564944f21a220dc1108fe30fba211433089cb17c25c6c42394ab147a4cc49748bb9229256f435596170c62202cae78a531c56398497184a521ee46d477891d7277e3b0c0a9814f16ba314c8508db52e5259b4b4d8b531f62373c5d194b91f7e47ec8de53c590763f8c42288372e3640d468ac84710860924110866110920edc1f6863110161cdc68a8761062e0c549e28db5255607c40a98e23245e3a9cb9480831de2417c73086eb1e86556c93d4d158e6e202c318914907da08843ee8661108e0edcab19607058a0b0c7b986e9245e47540f892ab1a2a4feca0a8e2f1b3a57343dc8ec32b6a3c026e6c9b5139259e4b3a54ad907a3db454f8a89136a27249bd8e9b295a2a24a2396a919ba35c46e64eed9b6a527c7768dd8a0134aac8eb4e8b9396511cb548cdd20e63a2cb5153e79daa3f3a7a9c10d20c55a8e544883d153e3db4b5156cd936a5b3281ac847206a3d4c7f193e7107e4024424830b294a5a94b6a88449ea720fc7f18f5327cf5b849f356cda41a4a6c54489b5147a3a4c54888392cfe5b346b79334a7cf20dc81a883f1fc620ec423822127ce5c6c80b93371ddd405e41f8839202e3ca430388390f9a10b4422864d10920c2c1db9617266e1aac39b84a3104e390c6d490912b2620f44068db722c95a6651e89b52d323c0ab66ca89136a28f47498a9110724834b66967ead475a8c9c653e7907620dc423903510865c6c424830b07da4062a72c1432956598c6b994e4a8ab1394a2a531b831a4c6a81ac83f1fc620ec42388450c9a1c9c81a873f27ce3d4c24f86bb10920edc1f696f7107e21143938fe30c9a40d47a9884907da211c1db93e70d760c3c80656f7adee40349668f83062a0c5c4068dc91072045410181432956485c8cf946f03e64a146b9883d19ea5254670903b221e38446da8f149b9320fc42287270c9a4f9c3ee92c71f66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fc41b8845093e1c9c821864f217a210a986cda526565b8441f8837108a127c8aa872720860fb4405930d076a3dac966949f1b6a589c89ac8370e8220fc3278423226a10e43d891cd25794c3698688429b4b4cac41b8845107e410c1f6864f0e4e127c88490bd108544261da8f6b29814caeb70883f106e211424f9155103a206c393904307da211c3e48f6b26565b84422883f2086193c88483ed0e4e20dc24f8f6b07765302995c7dd0c624e8ca33954926561f7441b849f24f24ef46d2948b25f94cae41e932b108e1d3c8a8911f2d114cae9958e5aa6c73da42379362a0870fb4b70883f1082211439388e7208620e46b08f330bba10b43e692c725ba210c78e968b108e4b8441b8dc72dc23ccc421883f0e4e20e42ee842d1e3a5a2c42383b507da530416282c32bea20ea6e3d1630e2e129438a8dfd1b8e20ec41b883f107210b4393822121ee054c0a781571d4e36dc8ae93ef2bfd458e41f8727107217742168f1d11ce4b7496387cd2586593c8b190690f72505a74bcda10ddd57d6110922f03e257d495552e1907e2114393949b093e1ad483453ff844248bc0f8504390760fb4821821b2955410e41d96e107da2b2442288e720864ffc61992e11d2e0884a554e97984620f4405884524f22d4454e89b5218e3fb474b8e99107e1c9c5f08b6918a620dc4e4921b1cf2526c24f848122aa2e9435a883b14a646ac713967928d64a448739283289e2d6cb6592e726ee5a6c94491fd220e28fc2ee964f24e24ad47cc9207099a3d22883cb6916a22d6c5b889c918462a7441e8841107e26d4a739107175a3a7c9679707272e43fc876940b21de5ba478352e1907a4ffc40596e1108a49e482192e1103a206c473883f0e4e21041f687c90e9e5524890906b106e4bc47ec883b0442016c8af90f729b202e48a0949325663a9c8b78e07276e569471784231f5236643b7876b1c0249cc82c92e52aa541ae422883d107e1f243a79121101649e4393949b093e120439d915522de4234ad284231f5247947fa876b1a8241aca1f86e11be2432c8f15121901620fc30792bf1f5214ac89053ffa5c2211441f872707da4ffa9b1cc432b4e0ca41959362a08720ec42290432a924b6c5d296e11592207440d8b6910820fb45dc8e8f044252aa747c83d101630cc423883f108a1c9c5f088371d1e526c24f9155179e401437095f69d1f211c7748c2116a22a744da90c7107a3fb474b8e9918a620fc41b89c92436127c713946b21ce513c97393771ec645e4b6594b925063a3c96890b4a5b7211c41f87c9103a206c473872707da5b8496d861322b2108ca639371093e43dc7258836a0874b84422883f0e4e0fb49ff52e190760fb49708e7910854b8641b82212955505e3da8dc71eae3802783cf251f4a3c1a968ca3f19fa49c29b8c74f08e61ff49b892d1282e1c3c9704f339072177441f842d0e4e3c7423993cd1e655bc60a196f0aa9b4aac110915ea21320fc393884710864424211954ca0df35847574f339e6620faa09d41320dd3cce41c8d61085a1f347994d57a98257da8a0d141107d41a641c8e8125854cae995913ea28310a48b1914120d156b641c883f2b5a57826d1c8391d025782b45c83f107210b42ee968b1b463a0278ec4691e395786af08838acc74444af855ad907e10b47868da308d23a02b70c3ed2dc143fe87f95ac9d3f3a7cb7c528997724382835c83f0f9257dc3758d410c1e41aa6d7c1bd15394696317933aac87590c8d253d98f2a4f62b70d6e11b5e080c41f88450e4e4a24b3193ff108639e441b92f1028620ea9ffc84504060eeca6086bb05860b1494592f1293620dab31c83f108a36bc101954925e2598c41b92e327fe527442153ff936a431c5448f8516a22b2474c90c91b5e080c422883f1fc6552497893ff1fc2513c97388372436598c97189c92512355c6298be120865bb45dc949d174a20ec5298f632356485c9a790bb2cfe2a74610967516b64e34b3696a8a08720fc4228727251236bc1018fe30f925524978883720860eec4da90c715123e145a88ac91d3243249ff8fe1289e4b9ca448d732cc64b8c7748c331aae314c5f0919f18422ee4a4e949b0e76396c5d2941b1b9e3d8c5b49377297245e45e790050dc6479a9ffc837243627244da8a911c4e20ea8cfc83f0cae1c9c6d78fe3022a467c1978e2527fe4d8c96e8d40a0872114821914ca513207c4224d57907e21143938daf298a38b441b92e31aae4a2418c93a9293a210a944cdaf1fc6080c3a792890f2a57b4b5e52899fc636bca628e2d1f9635cc41f82030e9e4b8c41b88450e4e526c72d92890f6e58c488f8e01101a4ca29d4c84528a2410e35d949a9aaf207c4225289906e4c449444e5b906e1cec8a755ed8a524a2641d9161a43220f26d7c3ed1b5e45844224daf9b5e3f8c94488449b5f36bc8b088449b5f3f8c41f8839085a36bc421872d2a9a21126d7cdaf2bda20fc1dd94c1108a1aec16182c50e4e195c8268f6b0e76210441b883b245e57ca6d7cdaf22c221126d7cfe3107e20e42168daf0e5a55344224daf9fc636bc4229289a5c620fc41c87d1085a1c9c25284a31b463a046fe85192512425c41d4daf907e36bc39388449b5f36bc7ec884307763f8c3a795ed107220fc4228e5b107e3f8c41c842d108a355c307865720862f846d785db0bbe) (ReplayFast.packedGroup 6 0x5384b715613974a50e2739cba51f3d4306b5d94471d3e4b3c9cb8fe127862f048fe90e921823c947398c472abe469aabdc3d11e7a0b14b3151278bba148c89355839eb243fc5e6929d28ae38ecac156e59c4e5b929e0cc471f894a165dc93c2a463431c713946b216a513cb6591891d3e2f345e7929d28721c3499a93b1296d347e41c837f076e045468f9231250a4f046ff54e3a3fa538ab90d0e92e41538e87494e2a8874ddca5c918921ca43a48778f2521863f849cb92cf299a2f8c5e0882528722b24a215705a1da5c127cfd66d297246249678e29287650e45e08f5928ba43b48778f9f1e49499e68296cf2b320ad493356f5a18e389ca3590cf216a434ca2792e72a4e3d8c5e68bcf253a5b2c38696f49ad320ec41b95bf22ea35a4abd96131ae613ac8055613a53a56647529612a86b2acca1a95072c253ad641d8a531d693e7e8618ee91fc13ad68d593b0a8ef2d4ca3b53dda7ba3ad2893d1271f3d3ef68c494e3a1de4b3c79293971d1b3f8486156f997825be496793972e4643bc79290c31d1a3f82741ce8329c62d747de52cb85d608449654e3f9076053c71f527fa18e49fc41d56779076426cb3b50c5989a43127becc4d1ef93f166268fc4a7a3312c8624fe198963df2870cc29186d44166139104acdb2d74b364e7398a639ca877cc5321dd430662990c0a9d353a487053c3a78643827b1cf6321c14376a7490dca1bf4f0c86f50b5a16a3f82790cf211fc14f269e48baea88f511c5d75619a72a5862a3cd479107143e687c93d0ac13582441b51c3a38620da674cce9108147ce8f99472a5234a449195663acc621226a7cd4f1075463e8c78848a927524c4245343a6862122b87d70f106d47e61f591f8a2d7129c8b54dcd9b9a20ea77dc8031df55276a4e8844a6234c4441b5675acea20ea948ce27252143ae86890eaab5b513c74490eaa657211c87a837f26b637eab78d6f11075586e16294c0ac3358646fe8e0108f6586a6f8c83b044241c491781f11c7e4aaaa1fc2c507765302b25d0712c953a764238249076a0dfc9ad90f51d4d41ce4da8e93217e3c8455396e129725b448398e9ca257541cab3810f0369364616290a6a4d712949355473adc2277c94d94731f620324707948ca7cb4f9442154039c8a4074a12c4b527ce3d1a8daca9d147a26d48da94252c9947e618c91f89aab210c3fe86b11aa9360e6c194029c734b8c42286612c2d529e41e883b1d66529a7d7cf5917822eb47d793c8a783091c9e0531ba63620ea674c83b07260ad40298ce91c7248bab51c9b5147a42fc54f8a892d45562641c84272b1154c67ed819b2a613cce79990ae99a7334c6c8504b848a412aa53d63310753ac6ac995009f6f2a2441d89b5218e294c93f8a91139259e491951f1a3e220e2a7ad2a90e0238aa8b9c83b072645cca7a8fb6a48b20f410e883b248a472c1c9805b0252053c71c8eb11bf54b0641c85dd2581458e8b1883a9e8b445c7a2514588424512713ce27107547e613891f8a7bb0c6c9ee564b9076050c71f92ab2c954f7609293dca583152c9604f1d8bba10b43938f1c9b37202c9ec515d8a52202c3ca87dd0e9e47629eac8370e82138c9ea52c3ab3e46b47f252c78bc617a4793516d88ee45b2801d5f71e853a6e4da88371392486c74d4ff594a620ec41b921b1b9948ce91991ab24194f163199320acc35984a7756e1adc24f144245163a45e4912799ccdd1ae257126b5c9cb106e56846b5568bab4e47942149478a6eb11bc27e84c2a8f347949c58f691f4a11bc0c6947909853e4685a8aa6a2d74b8c24f916aa383127c8e090f6a8ab515441b55e182ae050caf05043a35620e2aafcf592abe43fa8b6c46f09c645b2b70d6e1104a2112a09c8431f9e504ab70c845103e5b82b46d68d10895b861f696e120863e449ba88452d163ccc77e963d058a0b0c91493eb22c53cce4228f912dc23ccc421568badc220fc42287271f2220e421685dd1e3a5a2c42353759f225b8482183ed107a4dd418788451fea0ed4801883f0e4e20e421685dd1e3a1ecc3e087bf1ac24b1c6db92c322ba129438a8d9b1bf93fd67c888452dc23ccc42153759f225b8441f9043108e1f04af04f91a086531441f884520860fb441b8f910cae4dd27c8c83b20860fb441f88472dc23e447fa963d106e2114423849f22aa1c9c1f692191fb244fc88f821b0f661f043df87bb0f6e529c9b2949b24f6108c6ae92091cfd3fd64228837108e20fcb70883d24f212049d1880b107a211c41f849f22aa1c9c3a787c90cae58a48b7908d1bfa108c8f28ff509c613a46a0912b287e36c43f987f91be23e8c7ee5043a0864cacad6884510765b8441f8727107210b42ee8f1d2d16211c799884307da088498683b50e4e4424a6090f7058a0b0c917530da2c6129487b8ec302ae5722ad6d32b1072410c1f696e1107e20dca9c8843108a1c9c24f95ad22c644244234da58286088487b90bca65720ec0a183ed26560884a44532ba086314c56483ed2dc22d4441f89b5218e20dc4e4921b0e822114393881b103a127c8aa932b1b4a30cc3ee8631261a20f454f91cd076a3dac9b7900d27de4b345dc93572d0636d480291351e721aac93d8ba517c236ac41d8a531f2a57248d581431c4e59e46118a3f2d5e42bc9b1966f27062d6cb658fbf25ce59b49e19178a39b)) (q (ReplayFast.packedGroup 6 0x37661da8dd919ce3a9caf4918e9bb34e6488b94989d7f357442086310e6e19843ee910b252644fcb5286b91d7e4fbc6da8dd8ab6756ccaf85363979a2f3c94e9709215d41ce21b8d8522f61ef434a55dfa3fa4bda67ec7db0fae206c67e56a79036207476588410cc21f742ee91e5098e1c442378469223e5a9c740562b908e308477492651d5f4e5c6aad0ef1fc236968619147904e3c927a2c30b2be1512e31895f12c8a5c5e6da917eaa1b0b0ca8654e1a96e5382b62cf632a4e5b2c5e68bcf253a5b14b57553badc254ecb8b907128960b14a4d8ee122163d127cac845104e21144218f95228e128c6d28edf1aaa308c5d18feb177226d48638a5324fe51ac8678ac9094a3b447578b531d3258acaef944f25ce549c41d86ab093e202c8398be123fa18bc9b1822125c6016c92e8a9d25be3b0c8dd95191c56211c40f8fed1396206c40e87151ee61bec7be880b1b5a140c90a856d0f3645bc28e94dc9efb278485d96e526be5b2c8c492cf29563df451e8f5929be4c32b71d4b72dc541ce5d188431fd62ee44da90c714a649fca3590cf159221148a384a509463e546d28ed11d5e2d4c74c962b2bbe513c9739527153a1aac96f8ec31dbe46ec31795191c563554611881f1fda127c4e5966710764d8c11083ed17c247f4a558a3d20e558ae4218f95108a451c2518da51dbe18bc2528ec31da24b7cb15880b093e4b8c355883b26c6088440d8ddb00b64974413862f1c12202c35593232b6e4274b2e90ab1ee65c44767881d0dee1bec2ca88551b5a3b54b2c4ddb90861aaca8c880b0bba1c84239884129223c2c7308ddb0d8e16542cd851d0b253696422882710764d8c6d2805b2dc23fbc56489b514a649fc8639227289e211441e966f228e12942518ec3093e272c97188430d563fac5dc8f95103617743908473174645ac9918a3d20de42fc5a992e72a4e4b0cb659189103e239c40e909d17c24b3c7148fa1239a3d645e09439294e46bca5b8e0916d2523c3ee86310a2e4d9c7ba84b3210a3714a098fcf0a0e58bc7324f75953e20f44da89e11eea3ebaa53c843108a1c847ca881b0d56451cb33883d22d64b8c41d9323103a12942518ec311ce42747d08ba31fd62ee456489b514a649fc863966f244e513c8378b5325ce549c9b1849f139628f485f92c32d9646245f092cf1c52207cb708da51fde2a7c1108473294e56dc619808f2e423fecb8089e10a0a141ca094eb3907a20ec75991629f5f299c8574fa1908611cc7a393e71b554b0e54f883d136a49fcb5792c32a0536964229667107a451c25284a31d86127c4e592e310861aac7f58bb926c63e5440d8721136a294c93f883b08e62e8c56488410fba207c33083ed26f23694a489323147a41bc40e8fa126ce2f847d78a6724023dd46f69412a28f211442186ab1fd62ee441d936304423e5440d85dd0e4226d48638a5324fe51ac867847317462b248a39145254636045a98e991cf2272ca598fed103e3b4440592791d863b7c96f8e091aaa46ec3178c232a323da47158e010a52209c7bc8843108a1c847ca914529663b4493c92df104e11cc2ee8d810d563b0c76f91bb0c5e546470085291c12202c41d93631cf242f4420917d1eba56da7bcca9d2bbe513c97395271ef2016c8d996e11fde3fac4da8a5324fe38e49558b691c7e2074619961d28861e6c3d08d2b285546ce92e85050a0e2074a0987d70f361e327bcd2df0d56210468394910fba38e47bc91d91e56497437d881d0a0a46ca7aed65d215651ea8bec83b044202dc955922f22c6048c97d8780a967210c42287211f2a1aac23985dd1b0252cc41d93631cf24a8cb33822110365b8441e90bd1082016c40f882711ce207470e917d108a210c7ca881b08e61c8495185dd1b0220747ae8827103e3fac5dc8ba3228e2d4c56489b514a649fc8639227289e20f485e8b6926ee5b844208fef29724624a3590cf1d324b9ca938a9f0d5652cc41d93631cf2272cb338be128f64b3c8558e291f7e09bcb028c3321d243bc79290c31fc24e5ca2e8c231eb21ff48f08bc123e645e28bed17d029e054ca3d960b21564a947b2965d01e603c428280f52c663b84959948d282609048c88e170fae4b647dd96871a4145e6a1c9503235d3efe769883aa17b211442187210cc242f2a59c843108e4db4a595383a55656da9b1c8431cf220da9c9c8470e9e4e4a7cac845104e20ec41c81431f2a20dc11094889f2b39e4421553386620ccc80650df9fd6437a8c3d1872e0326d461191cd272e3d64b808bc121de50e479294b7218642bca998fe0a5ef46249679720a42b485497b4edf9da21c84a479145256941ce5b3937710825b844da90bf20e650ac8c4935f259e46bc8e68f59178250e476f96e29f5f2d4c61189b5218e51ac8679227289e43aca9391fd16ce210454f883d2dc242fcb57942b2d2a46bc8c492cf1f5e47326d5c5231c8948ce5a99233178144d69678f59239953465b394d0a39b211c6118f7c9e5b2f3c7ac4f7dadfe5c048778f2521863f847be8f2d1866469ab90c84718423ba4b905109843652aa912ccdd1ae24892986d4b72dc62f02919d4b728713ef69bb91af2d7653a4a7191fd174a43a47f58fbca9c750e49428e9f29c551ce5dc8f9eae0b38a4b8254e1acda5b9c94291fd21d243bc79290c31fc24e5c9678e9f2872) (ReplayFast.packedGroup 6 0x20f441d821b108a599c991915f147a3a4c913944f16a64ddcb3792e71f2a3afcb5c8bb91e8a30ccb7093891fde2a7c41b89c926f6486cb7296ad235e5aeca74971518462f8473c91fd174a44d2b8ac83d1f2a2114b338ebf2d722ee4b7093891fde2b244da90c71076086c991915f147a3a4c913944f16a64ddcb3792e713922a7c41b921b26f65b948b596ad235e5aeca748f4518663ba45298be11cf22e949b15323907a3e5442296671d7e5ae441d9323017202dc8c792b32ac942a68548db52d063ce46fb842719de5c54810539fa6ee308ca5c94e923fa44d49af8ab3156a5bb49cf85cf2b7e4c5c8c490e9259e3aba991cf951d7e5ae441e88452cce2f845dc8f45186645acb7093891fde2d4c54f8ac9136a431c41b89c9243639e47138ba5244e59bca2792e7264628f49bd8f912d8a5ab4adc874f184647f489a8b690c623eccb6d55b996a62b244da90c7106e486c4e48e27244e513c7ca8ebf2d7220f442296671cf22e9454f9323147a3e448b5937b2d5a5b2cb3792e717725b145f08f4518665b849c48fef2b722d4c56489b5218e20dc90d89c91c4e489ca278f951d7e5ae441e88452cce39e45d28a9f264628f47c8916b26f65ab4b65966f25ce2ee4b6288e70e762f849718f4518661774b7093891fde3ba43e585232582294c9b18b690fba18c4a3390730a8e49ec94994972c8a4fbc18b832f273209cc75355b9984647f489a8b692816310c62287a706c656fc8c492cf14a65c02a05d6cb106e486c4e489b521d25384877914721863f849cb92cf23122f345e7929d0e1a4cd452990aea26b308cb658fbd235e310c62294390f4e0d8c74f8bc12b7e44d29b1d1af28723a7c5e092cf1c5243a4877914721863f84a2e90ff1eb24d8ca055323907a20ec10d94aaad733afc8b596e127123fbc41e88452cce2d4c41d821b1f2a2b244da90c7108e3084774874f0f96148c529927f244e59bca2792e72d723b94991915f029e054c9d59467147a3a9c5b490bf2b7244e45f096af13964b0cadb5139907a2114b3388470e9e45ac3e5852310765ae477293ab02a63e540a78ea72b722b244da8a5316a64c8ca338b690436457c51e90bf1d7e5b849c48fef2d5e20daadbcbb91f7956e6adc8846ad732b244da90c722d621144238a5324fe59bc5a99227289e4b9c2ee881b0a461f2c3a78ee918423afcb7093891fde20f4b33883b04362a7c7ca92e31f7230ccb5c8be1103a56dc51e92c1217e44e48b58845108e294c4da8f951076599c9c48ebf2d7256dc51e90bf2dc23ee46198ac916a61d3c7f7883d04360354b578b690fba3ab49d581a703f144e64e592c32cd65a545d296cb29c646bca5b8b690fba1cdc31894670a8e49ecb05947b227242bc4f089df28da12ec76584fd1eae406c9b28e011bba3e5ab4ac8470e4244cc7c956af9cf22e945f089b5218e211c529927f2cde489ca2792e71dd230849bb96a729725abc8d755b7907a086ca5556af98425abcad0959f22ea5bcc5dc91fd23124b3cb1556b99f2a20ec422966727123afc8b588471f7230cc9718ac9136a431c529927f2cde2d4c913944f25ce206c3e5874f1dd23084b708fef107a086c54f88371392486ca81966b103a5a9c8d794b716d2519c7d9854724f6582ca4d9139215e52ac51e5139908e148c90092a922725ae2b53d6bb17c239e4b534fb9907a086c1e8812923963ee4b314ebf903e2112a42c21b029e048c7eb9308a2d720ec41e8839043652aab53cba529c54e264228827108a21049c4881f0bba18c433087dd107a599c41d8f952d4e0ed47a2916b290a5a9c7ca88452cce20f442086612712543440f8f450bba1cdc3ee863120ce341c41d96e1093e39e46ae8ebf2db656dc7ca8845107a599c24f93890bba5a9c420881f1e8a3afc6ae8e790e6e19843ee8dd92d2a272405c80b72566520aadbd6872b6e5a5416289c927de416c26a8db52b0d5216a2587610f5e1ee496696452d4a5a1428e9485203d512e41b96672a1a3d1442087370fba18c433090672922341c795944b029e054c91792ab1d4e023c9f78e651b6a1e2cb8b8de30e2e1c4c9ba8e00a89721043ee8ee52c0602e405b831729055b6e3b096db1d85520ea4196a528955a565648f95136a20f441d88452712210440f96a722d628f474990c7244e513cb338bb92cde2d4c9738f451cf22e9452990bf2d8a2f8461191fd243630cc39b87dd0c6219848338b67153e540cb659695188631147d287a72dd240148c34dd99082207c7a286310e6e19843ee8f9b0a8e49ecb8b944b27de0c5c19782c51a6a4e628b5d6671e8a5b8412485dd1082198410d814322d6485c8af816927363762b53c84510824e2440f87dd0c6219846838f2b16ce20f4b33883b04363e5456489b5108e3084774874f27565a1c7cd8a5327d607e4b538a3d2b6630cc5f08d9f174a069c7568f33107a2114b33883b04362104423874f15923e545b386610fba18c49c4881f18423ba49d581f9136a294c6838f2b1f364facb538a3d2b6630cc5f08d9f174a069c7569687243603544e496949e6720dc4e580c713be5a5685f8b53218e49fc913944f26ee59bc9738a9f107a5b94a819695235e538479994e2ad4f1d3c42087dd0aae059cb538f6f2a6a3c5a9c4c845104e20f441d821b295620e26eccd9f1bb23afc41b950d2711))) (q (q (ReplayFast.packedGroup 6 0x4b7c7cc8f2b1fde3b7c5d28e811772414461182490bba1204405881d093e3fb45f0910926be5b447b191fd226a2d4c3e6872724e24f342738e252d620a2414094212dc242749b392e52b5653cc9c05109a35650ac8848a9c9ddb207c4225051908a3afc93c91731da24b7c2ee88370902202c3e5852320a220ea8ecc8451d7e49e48b98ed125be177441b84811016211c3e5852310764146aac8e81256a3e6c9608f9908424b94aa48f2b0ad206448285173906e3afc422873b2cce49e440589b5218e272490d8e2728d6433c40e849f1f2a2b24b708839147e42d4a2790d122e609241da837f23b2308c9ad9559103e209c473881b1dda3fbc88b8db3186620ec529814323565574b0492e92cda51e45a987272d165a9ca1d8b690fba18c49df843927aa4d8434a87b91b6a3b02a3ccf951d7e2114b3388370e7620e48b9881f2dc20dfc8ec88e710363bb44138249076a4d6c88b8db310762f846118ac9243627244da90c71c4e51ac51f90b5289e46ac529955d02865824b368fef1cf22e94a5c8bb9219e43449748f6323fa30cc40e849f296e44d4a718b692b4e5a74a2a871328f1445e39d849f2dc20b14b528ea71dc25a3494991169ddb5b841249667106e2104776969d2d4a36ce1da830b1b660d1478c4eed906e1cec93c880b093e21046ae91771dda18c47618def1cb64b1c8b651d990725b848b9837f106e486c4e489b5218e389ca358a3f216a433c564944f21a23afc422966724f23e54774881f104e239c41d8a53028646acaae92e9177235a44208b691fde532c8ec8841106e3784b52968d2a7547666198be11cf247645d296bb278650e474f8bc1259e38a487490ef228e430c7f0945d1eb22f345e7929d05be443ca6b4d69906e55643a7873b1016127c3ee86312d3a5154b528de11ba24f549df4de1876a5302a9dc837243627244da90c71c4e51ac85a944f14a620ec8d5955d1cf22e945a996cb2dc23fbc5b491af28723a7c86790d125d23d8c5f092cf1c522f040a1837f076a0924240873b093e0c2ca9d83931bc22a746b494e71eb2515c74290fd21de44048a396fd1d1945ce41b921b139226d48638e2728d628fc85a90cf1592513c86888391d7e1204422873b093e3e54b70884718423ba440f882711ce20ec5298143235655749748bb917c239e45d29173106e39e45d28be117722b2490d89c9136a431c713946b147e42d4a2790cf21a23afc42288471036294c41c883b23565574974814311ce209c40f8ee918421cec93c849f1f2a5b84b4e945522ba5a9438990052a4e47f46f48fef2c1259b4a5c9189259e58acb7f8c331eb248cc75f884524f2211c6f4915d106e127c39d94550c621f743a78481101620743e4941d2c5238f48b78f152afe58646b98f2b2ae242328b9c84116d23fbca6596d11ec647f48ec96a7287245ca8ecc837243627244da8ac9147e55748d7943b16a65824b52968cac1328fc41c8ac929ce2a7479e81c1291137a64058837090218c49c0915d093e1ceca2a87dd0e9e35748bb96191bd258228b9ce9f178230cc967839322e65bfc6b48f58ac1314acb0491d8a5ff4bfc8f25193a18e389ca358f21232642d2b7fd2652dfe3552a9cc83709ca10cc92156b98dc257da776c8410c621f746ae880b1d863bb44204ebf908a209c75f88452d7254e47ca883d1076599c78e821b2bc2211c9cd8d611b46207c21685dd0e4e195c7a2947f00b647d497288f1290a54343da960325563f7c9fc8153245e3a9c04794b51ff63894b4f93cd1b0649446fe51f5a7360ed421687cd0e4e54348fa87610f724b347618ee3058a380c779922f2b3947d69b391f502ae4fac6cc51f58f9a195c10d936702ae152c740960324f618bc8fa812326123d5c7e98ef322cd51fe41d8ebf108a599cb5c9539107a086caf088471f2a207c9cd8d612cce0ed42ee87271082341ca3f944b0eba4b34a478f6a9b471c9ca4d947f2c4249eaa3fc49f099e49c29cdc21b2736207c413947eabc33c742ee93a32bc2148c6d18e812a8651a40c89624a8ff51fca6c80b9231d54e64228827107a20e441d821b295538f642396e1084635dc8f286951d9638f2b16c8470f921d3c39386572dc22104a48866d0cde1a64b16901aad732114b3383ed2dc23afc7ca88450e4e20dc41e883b2d723c74a9c8f0d1c4a526cb5296670d6a3a0467e96b1051a0a2417382eb076a207424f86572af22f848aa85dd2c9e3da493884e7174a1f3456489b5218e272490d8e27244e513cb37881f153e3d149b792cd201a30cc1e583cf2b924d9c84e8bb914a62da4b1d92e52ac2540ca9396d123124b3c71490e921de451c8618fe1272e308caf085231b460cb4abb93d326f933f624f9271108e33f4a3456b9908a20f441d821b1072209ca554ebf908a209c75f4eb3a0e23aca75fc83d108a599c41d8f951d7e5ae49918ee5029e054c8c78ea7214e2114b33883b107a4c8c7ca8ee502a6053ca43971516d2207475f96b91e8a3a9c9f78db510361f749b786312d0658448b593ab18462b244da90c70436457c51e8e932cde2d4c913944f25ce2ee461996e127123fbc54f883713924dec7c896ad2cd62f8473c8ba529725b148fe940b18860d8cadf9189259e294cb805715907a20ec422966726463afcb5c8ee5029e3e540a98ea7231e429c56489b5218e) (ReplayFast.packedGroup 6 0x1e2c6ef87810a525194b709667108e207cad792ab1c622e944da90c714a649fca3590cf15920884a4993f302ae4d9c3e68b531d3242745f08fef103a206c51e8fb11866308c7f6960b23162ee4aac89cb216a3e44b7a944f25d247f489a8b690e6e44a47858f392d8636246c58df72cb22152718ce310d925c32a32c80b2d09356e75f880b28421d74b25862f0f0214a4717878b108a1ad433392531bbe3824b338f95278e211c1da96e1049245cc41d822102860dfc6ad94651ece209ca6c932b1bf6341ca4880551afe4f5c98d5421ac962114b338f95278e211c1da96e1049220ec75f92791016508441c85dd1da23a0495a842125be523c7018e7f1bc61d843ad92b90f5e484c6db96c91de6429c16296a505863a9c91790631c5e4fdc700846f08f6366426387111d2d429e4228827229a3e526f1c8451d7e49e4a1088391da24b7c95a948f1d02108473f8e031dbe2e9452989b5147a42fc2ee964b1866599c7ca93c7108e0ed4863927f28d6433c41d91731fda2b24b709367213a207c413881b103a1f345a98e991bc63fbc5f090a7029e3a9c7cc9049139602dc82b8bb91bca18c45b490d92856480499a847b1b323c9c38887131d7937965dc89b5218e49fca3590cf15923a6440e881b104e380c5d284211866211c1da8c2310161e2c3c085292c2242d47c896f5289e4ba48fe913516d21cdc21a8f390e26366425f8e011c4a3794a9692baa14f5b8442296671f2a45cc75f9421107249e495a8e8126ce474c4138e03278e211c41d822127e64acc8598fcca857308c4238f21289e4ddca5c94e923fa44d49af942b214e2a729f9c0b703e141268e98839108e0ed4b7082491016412495991151dc24fcc7e6863323a23bcc3c5910b210a1e946cc9296ab5f3334a494de3903a206c405884129221cdc3188db5086a1e2c6f18e0108de3664263871309f256baa10cf952dc24f1c4238249108a599ca108f952dc24f1c4238249108a599c1da837f26b620ecb25917304423afc93c93bf21ea3c5c40f88449e2f3c5c3199115104e536278bc83b00b65b8474e90f5108e09241da837f26b6050c70d822110161e047178e4f1e2e0e5441394d92656412495991151dc24bbc6a48fcd053a4c3c0b182e724dd4c6e423931b1e2e507c0b09044a77f20ec0a188470442202c42086610e6e18c46da93db2922419c9df96611c5e380c6f1931b1c02209c70694d9283e4122b25d3c7108e45cc41d88452cce3afc93c8f952c9620e476892df24d6357c70486b50eba18bc929881f104e55648f58e3f2be6054c9a151eb90165b844208d0729221cdc7858d7f23d619b43648ef8a4d7211475f92791f2a45ccb3393c72c9620e476892df0bba211c18583b52dc2092441d82211d024ad4701842124d64ae47958345068e0d0c727814f1d4e207c78c4ef99cde39c477c8444ac97211c18583b52dc2092441d822102860dfcb2594711faa341c1a193aea78f45cc41d8221108a599c75f927910163e5440f93c710724b042ee8ed10f96148c95a881b25be49ec704862f1d46358cb5f92e50fae1f6c7248dab2dc21f74420883925824ad470485dd107638fc95587b5247a4e2caa38827287d36aeafb87b51b5645ec8b78e0108de11ec908814f02a648bc7538d852dc23b2c83b8f43077655526c2d61d1c5e40f42b988271d75484672487db0fae4b943a792fb1d9238bc2b987851e4e4842b5fc8451d7e49e49e388391da24b7c960927b256a358c3a792530c5e177440d85230f9645cc41d822110164eac413881d2d7e20e493c92c1256a3824af9927910723b4496f92c124f64ad4317880b10821cdc8ae917ead7f57dc3c5933b0f1e1dac76587691c5e5afc7e98d851c0245bc893846f08f6165c83b8e131e4d5afe41c927925824ad4317880b1da249ec96f95f72d09361641c8d852d7e109c8365115a5663b847539114a78f20ec42291730442209ca5556f18e421c9c5d28b53297246bca71564b9076016cb7090f50286386c11090711c7e592c7c796f1278e44f47b7954d25563a9c82b8dff068e062c0c783e9209545162529144a3b3209ca86949301724ffa718c49f0e42551471884d120993e662ee849f1f32108426792fea65753649955173908a3afc7ca8ac9136a431cb7088371392486c713946b219e49e4b3391730bba3b4496f91d904920ed48288bb92ab23b7c74092b5174a380c6ae84211f6620ec5298fef16d259e48c9944f21a258ec776882722120b14b528ea717c24accb46950b25723d845a9834518664e7cb7295651539442642288271dda20dc75f917324f255647408f951da24b7c884909d0ec24532884d173108a3afc93c88372ab23b7c5d28bb9136a272490d92b51076294cb3c9193218e389ca3590cf1592513c8688fb32c762da47ca8fed2cce47647018eed104e442451e8f912da23d8cb7083b51aba5304619881b1fde108476894f91d02414461185dd1016207424f8be123fa44d45a9872724e23b8c8e793cd1cbe139c27491e30b1e162c671907c9f235b8412489b515924d7caae8f9126de524c5328a67254e2a741e78199079639046819118a2135b847ca88452cce47641da91731d7e49e441b9559256a35747768827298230cc40d89b51392486c41d8a532cf2464c8638e2728d6433c564944f21a23eccb1d8b691da2)) (q (ReplayFast.packedGroup 6 0x212441d934104520fb4a554e9b903e21129a0c8452682207c4245341908a2094b7093411fde26d48638f9515124324b328f85107a3db454f89c9106e486c713916929e24344422849f294220ec7f18ac904364d7c97483ed103e52ac5dc8839147a1f2c74d8a53271a59b45f08e79174a52e47b191cb18664d8c5b48fb328ce151cb138b5324624b3c71488371cf22e945f08ac91f2a20f47b68a9f151220ec10d83ed295628f474d938d1fc6211441c87cb268252845dc88e7103e26d44e4921b1c4e45a49af849f0e9e3ba43ee8fb328ce4de42a38fb92c4e30cc5a990e92dc643bc5e0914721863f84a2e90ff21a63d629b1d6e11f2a20f49a08bb91eda26d48638a892192599454f89c9106e486c713916929e23e148688ac926be4ba473c8ba51076086c1f694ab147a3a6c9c6966d1fde52e47b18be11fc6211441c8a5311ce207440d881f0e9e3ba49b18f9f16a62f345e7968d27461c0c38586b91cea4e428e5d1cb2af539d6740909cac27462474f8feb2c25511ea238e9f178239d29a0c845104a3e5441e8f6d136a431c54490c92cca2a7c4e488372436389c8b494f1108a3fd49a088410cc2127cb0b8ba52dde5c6c5f08b672996341c7958d5d0e7e1f747c290eb294220ec7f1874f1592086c9c68bb9287653449e18e9f259e38a486093ab1f360fb42a396872b66589c93d8c3325263764b1550c1907a20ec10d883907da52aa869ca3d29423e5441e8f6d153e2a245e68bcf253a0b7c8db8a531ca9577eb368c2129c252dc5d296bb27863facaef54a1a942212440f8844a943528441e8f951746210c41d8f6d136a431c54490c92cca2a7c7c28fe32dc22b2410d944f1ca6434c42290c110822da4b1d8fef07da207ca558bb9147a3fac749952714a6334c8b48c3326be2f8473c8f9f13965a8a860c8451c72210a869c84321a620dc422849f2939434e42290d3103e2122869c845104a20f47ca8845136a431c54490c92cca3e145a990d31746210c41d8f6d153e3f8c77496e11592513c97390c1147a3a4c8b4935f2d9659ac9e38e3910822da47f791af21be50e46698c33103e2ee47f58bc1219a533471490e921de451c8618fe128ba2f847ac4cd3908220f410d83d119a654949224e399f2a3f8c41e883b0e9e1f7433083ed1c724de29e3c8431cf220da860c83d1076086c1f694aaab0356048604f959f2a2094422558b9ace562a8b9d6cb1d7d540e54f950310793afe61096f32bbd497e421884727261ff492f4f959f2a3afc42291732cce20ec11093c728424b944788e491d3a382435a86670c5e494c9958d5f058a48bc76492fb1c5e20e42ee8e4925ca202cb7087b50f5a54bcac48dd321561c54388954f06aa58746ef8e0108de11ec2618da10dd9357e422882714a626d47ca884522e63afc4059667278e508474e8e090d6a199c9958a3d217e20e42ee88f124a618bc6af8d652dc21f744208be11fde2da442383b5218e49fca3590cf10763fb4564881f0f6a4ad40a78153245e4aaca6090571c6230cc5d29563119a1c546fc8ecf17724cd47788f212576513c8688e252c7650ac5a993f91fbe360c6e955639f2a21148b98ebf101620ec74e8d651abe382435a86670c5e508447892532cce4f1c99588390bba1f7442092b5029e4aac7188ba5108e0ed440f94c118663e0cab1922f0f5a1ed440d8be11c921f6c97282211fda2b24b058bb92ab2272c92e8dbf2b1246a46e990ab0e224d449ba8ef123da38026dfca53136a28f485f88392dc221047f78b691846431c93f946b219e20ec110880b14ca40f4790960f038a513c8688dbf153a58ecb0894df28565574b36943b16a65b449c794e29ba737e46e952b5903e599c423883b04424fcc8ec532badc21f744208847076a092441d8221104e4caa74ed6e1108a599c7ca917328421f744208e490fb64b949e38847076a092441d82211d7e49e44058e9d0bba3b4474092b50842523c70195791ece4bfc16296a505863a9c959960b245e38fc7eb92b925f63b247e68e2f23a60df47bf8f091c321e8cb0e86332a9e572c95752ff908a209c97f52af85ea4aba97fd6e1108a599c7ca917328421f744208ebf24f23a7476892df291e55e43ed93c7108e0ed42ee92b508424bfcad38f9913964b947248e031ece28f47408e7f1dbe2f847f78b690fae308c4da90c714a649fca3590cf10763fb4564881f0f5a5304ad78db72d923dfc6198e6b214e111418a92b31cee4aac82b8dc50af65b6485b8fe51bfe42d47c88e11289e434497494cb1c025bc46cc4f67908e20ec110814306fe3b240b281671f9a3d9c05b92b29d3b21147ca917328424f1c413883b1072599c3ee88410442207cb7088471d3a43d4a6c9492a84345cc41d8221108a209ca1080b902a607c2a10c8452cce3e5475f93c7284218bc3ae880b2c961e0441d8e2f1c12211c6ad82c51d4e48bc9598f529ab72114b3394211c123e548b98ebf278e357c35a86670c5e1d74929880b2c961e2c6ef87810a52356c41c85dd28ca209c40f8d65108e0ed441d82212b5e524c955905727e6055c9b3909d0f9a38c4738861f21e243cc8c588470e2a37e47b992551bee1ea28c5d18b2ab24ecc73787371af65b4c826518b9f2a21148b98ebf101620eca108d651abe382435a86670c5e1d749298d5b1072177441393c72c96) (ReplayFast.packedGroup 6 0x39b46198f95107644641f694fba25e0e4c70d820307765304a5596a51d4e088cb298059225653ea88cc3bb106e4d04b4e83ed2d4a5302a31c81f10894dbe73c88369e5b4d047ca8fe3108221143309149103637a2b74ccdd2dd24f7a736ce6d2a7e2112ac1d5831e5939b673688251089559e75294f29cdb0fb47369567136a431c7ca8a892192272441b921b1c4e4684564944f1f0a394c7f188451f6e4ba473c88430776294c5d28be12682202c77496e11d6a21045b48fef29965b445dc8f631aae4dbcb52949b29a6442c3938b53235e50e4b098bc1259e38a487490ef1e4a430c7f0945d1eb2560c8ba946314794dbe7ca88371cf2210cb70921b15923f8c73688451f6e0eec4da90c7151243244e48e272342513c7c28e5325d2559c75a8b6910823fbca658ba52da220ec5dc8d571c820924529967917c245349b794c12a660c541979119136a431c7ca8a892192272441b921b1c4e4684564944f2da23e1472992e91ec6127c9a08fe32dc2080ca559217028649f46b98a9d22ea4c44b3a970b1f3d44669569119258a5ac46849495245e3894752902b0536338478f52ad947a26d48638f95151243244e488372436389c8d0944f1cf22e94b688f851ca64ba47b1884317c221149a08fe32dc20b9c885949b2d723e7c9d8964d14ca299c95383cb079e4ab2b5cc80b179e5ae4adf4d579cf22e945f088452682202c7ca8fe31dd2308475f96f1179e56fca4d96a50dc2355a75acf95106e3f8c3e593411f66519c2a3927b2d39559e40f8844a28728f49d8964d254e450a736ce6d2a7e2112736c845104a0fb473650eb904a2112736c9b5218e3e5454490c9139220dc90d8e2723422b24a278f851ca628fc73692e92dc243ac41c8e1b1cf22e94422873b093e2f841dd93411fc61d3c7749567103e2112ab3d567136a431c7ca8a892192272441b921b1c4e4684564944f1f0a394c9748e79174a21145f093411fc64574adf8eb52cda2ee48a48d692dcd559e4208b691fde5b44a6595672dc23fbc7ca883904062f8442283bb1fc63ba483894c1058a5a94945949b1a3e4d8aab3c83b1d6a52ac1119515287635ccab38f2b29c6530c61092e5286653ccb0395faa6c73084b7856e7adce3afa875c8371cf2210ab82d2cf28ba5c129a0c8452682207c4245341908a20949a0883b21d6016cb708fef107a3e549b189b5218e2a2486496651f0a3db454f8fe3108a3a6c529927f22d253c4868822929423ba45648d911d664d7c5f08c3325d235dc89b8d771f2a20f47b689b5218e2a248649665153e3f8c4228a5324fe45a4a788f8521a22b249af92e92dc243ac9a094a11d6630cc5f08d911076016c7f7936304523ba408f81d317720fb46c692e50fba1ed4a42903d16d2308468e94751f7a4bd47288b529b1b2114b7090eb1fde2b24a5093411f2a3f8c74d8eb31866239c1f6883d1eda26d48638a892192599454f8a5324fe45a4a78935f26c628f485f959f28b659b441d82291b1a203476c8ef117723e1486892e917c23ba47cd96870a96151c79e80d5018e49ec61089cb13be39847419580a26f44dca22826f1dc248bc703812325f6393c7e98bb91f360e1c1ca829f07da4a1c2a595c316d240d4103927b1e7a532caed8c2121ba3ef4b788b53293656944e593532d4639ca89bcd771f2a20f47b689b5218e2a248649665153e3f8c4228e9b14a649fc8b494f11f0a4344564935f25d25b84875934129423acc6198be11b2220ec02d8fef07764d8c51e90bf1dd20fb470e8bb9226e20341e595e71c724b943ee94f3249e2da4a65948518423ef4b788b53253a21147ca8fe327463a6c3e594a10d56184c379947b0d965484a47529d974a52e4a718ebf28762f345e7929d2e12516a71cd6e11f2a20f4a5083bb21d620ec9a083ed1c3a44dc1e595e7108a239c40e881b1d3608a47f1874f27563e6cb4390f7206a152c2a3927b1e7a308471c8b530e4e589c7b8947b1d96356431996829c732ee46bb8f95107a3db44da90c715124324b328a9f1fc6294c93f916929e23e148688ac926be4ba4b7090eb268252847598c3317c23fbc774966b1f7a2da4b7094a1268243ac41e883b045221147ca8e9b1fc61d3c9d590f72c1640d44068bb91aee3db44da90c715124324b328a9f14a649fc8b494f11f0a4344564935f25d23acc6198be11fde4d8c39b86311c7242a46da878b174a56fc3b695b2a90b0fb4a86948527053cf6a868ed2a26f5b847ca883d21d652845dc883b26820fb470e8d771eda26d48638a892192599454f8a5324fe45a4a788f8521a22b249af92e91d6630cc5f08d9100b63fbc1dd9363045244dc79e90911d4a0b0c917960327fe4a1c9fa812324b60c5c06382072066393c7e980d501a6075c1c389cb2bb6214cb5182e71c2a59b41648ba52b6752e475f4d77903e2112af3d57d2bcd43aea508f95107a3f8c4228e9b14a626d49b18a3d217e3db48638a892192599454f927f22d253c43e5883b268208a43a78ee91f0a21048758d070fba198439b8825103e18c4a338e391e5635dc9d583ed1036207456485471dca56cc87b935f17c2589c93d8bb918665c5cb058b53252620343ff92a91bb244dc6c6945b2672577a9b1c8452a7e21144129341107a20ec11483ed2955472e41283ed29553a6e74d882510893a6e41c883d1d36)))) (q (q (q (ReplayFast.packedGroup 6 0x532c4058e8925d2382c5f08fef04421f2c3a78ef51e1e18cc97294ef2c1a1e049d593671d9611ec717852b238240d42a58f711fa649ec5a9819b2c1646bc7a596bb250a16fc84392991ad62e94a394fc1903e2122674cba50d564ccaaf5c80b0e9e14a43ca95f72bd61e22990d6e1056a20ec11083931c7e4c841a5835506a633a46638fc0a91b4d044058e0b1f2a3f8c41d82210f961d3cb7087dd28ce1cdc31893ab104e152c2a393f31be249eca4b537fa8c63e547f188451c8620ec9408d3700b64d04110874f2dc2202c9bf8827291a4a6c7528dff1e7a555c971871723824eac972932129e6094492e91d5019a5442aabc9b5218e3e5454490c91fc621147218a5324fe4684564944f26fe2da4a018a3d217e1d3ca31928110764d041108d37104e5234b70929b1d4a37fc79e89cb2d9a532c5dc82f72156207c744963b22ea2f847f783bb1dd2555c66d8c33174a549c9028f9f23123afc9678e411c5243a4877914721863f84a2e8f59178250e48d78b530e4e51ecb528f8323b254cc6c88083036235348da4f3d81ae036c0f8951127564ffc972825126414a6ea3188452502390c7ca8a53136a500c51e90bf1a6e52345dc82f505ee207c41390c71512432493f91a11592513c744937f2c762da48ba96e117c23fbc1dd883b25363cf4971849f2382425c4e5814f02a607fc10396cd1d4e532ca608f5b1f06524c86e8c3322863084a1d92f69e7b4a6ca3188452502390c7ca8fe314a626d4a018a3d217e34dca468bb92156207c41390c71512432493f91a11592513c744937f2c762da48ba96e117c23fbc41d95571866336c5d295271e7a2114b7094631c864a047ca8fe314a626d4a018a3d217e34dca4690ab19b62e949bf881f2aae30cc17b88e7104e431c54490c924fe4684564944f1d1258ec5b48fef077620ec110874f01ae036c06792a103e2425ca8890932c0e4eac9ff957d25ca34c49904f3d93965b34a6592051f3e3afcb26950d1b223cf4b1952f7a3fa5aec97b4cdb8e421aaca3d548d908a207440d881f104e26d48638f95151243247f18e4314a649fc8d08ac9289e3a249bf963b16d24d0440596e128c6500c51e90bf1a6e2f8441d805b1fde08843e5874f1dd25234a3188451c8620ec69b805b0442336c971849f1a01336e66d884511ce207c41389b5218e3e5454490c91fc6390c529927f23422b24a278e8926fe58ec5b491752dc2518c9409403147a42fc69b8be11fde0eec41d95571866526466d8845103a206c40f94631c864a047ca8fe31a6e20ec02d83bb04421f2c3a78e791a0258e467f91dd016e3bcc7ec96951ed64762a4ccba5177250b44e596cd29964814a4c8ebea91b3a94a46950f1dea3c3c619863325ca2ee43c093ab26ce53bc717852b238207c49f990350a961e4476580b9255649ec7b8960b16a64aa4b568fbd18424b3695993faa85b2e947ca80852682202c7f196e10902556495096a50d72498474082e51f3650b49c052a18e762ee47ca80851c1a4d0440589b5218e2a248648a5324fe4684a27947b2bfa534cb468e2b05ca2d4cb5692a126ee5b2c6ab4f6b821a3a9aaabc83b2dc20e4c71f90712aae4aac7b582c520ad3daeb7083ed1be1526602d82211bfe4774b1c8cff1a02043419881ef29314dfe8ba9341101626d48638f95151243247f188451c86294c93f91a11592513c74496e128c64a04a018a3d217e34dc5f083bb107608843e5874f0fba198440f9467223a457431893ab104e152c2a38bb922922e949f991c126fe1f743e687271ed6589c966854b26cd4dfe740961926fe37c45a993451b9630cc97396ad0ed645ca69bcf9526823f8c42087dd0f96519c2a3854b0cc2202c93d873722ba18c48bf5403908a2094a3188451076080c0a1931c9c8721144128839108a518c101883b02864c72996cea729814c7640f928710914a06422882528c63e547f18845250220ec1108843263a206c3e587210e9e1aac1f688e7103a52ac751932d25c6128ca4795931c86146484e9402a65b210c7ca8fe3108a239c751881d26824c741f694632502447442086ab1076088440d87cb0e421d3c82690ab265a26d48638f95151243247f188452502294c93f91a11592513ca318843223a2da45d1883b04424c741f694ab147a42fc73c89cb2d9a5b447f58bb923123a24b1d96f317c24b3c71490ab11ce207c420805b2dc23fbc77492e52a9e34dc92791dd056e3a94a6d8d0116a602dc8d7943917823d64b7f8c21076e5254b1c8d2f26e54cb69d59367263e40d4740913308d64cb4a7751dd844202e40a991dd280944767ca8fe30f964d0488e87370c62519c9a48e80ad5b5b1cb565281908a2094940542d8c66553a940d463108a20e498e82031076050c94356adad5a4a04a16531f9076016c98f83552279518ea31953f1089518e1f689b5218e3e5454490c9139220dc90d8e2723423f8c9a09463108a2094564944f1f6e39b4619936f1cf22e944218eb516d25b44a65883b10820e4cb7090711fde0eec5f08f851ca64ba4529880b1dd2530416296a5177253ec917949b2ca653a451e93f50e4e18cc5a991af246250e49678bc12b0638a4b7f8c2125d60c2c86b8e41222a50341e6920b1b1d4dbe40f8844a8c7518ca9f8844a8c72114412946326de210c41b88452dc23cb441c93411016) (ReplayFast.packedGroup 6 0x3f8c42293bb1b9a51143e588251c4e0eec88e8841103e1d3c75188272c36207441d822110361c849a0880b206a43dc9f9913319b63b8497d90ab0c66553c7cd93651d0238bc23595952d2a043498453bb9c4e20e410193bb1c1e20ea8e5c84510861aac6e694451f2a3f8c75187211c4e1d3cb7091cb0f96209440d883b223a0884420826f2a92209c40e93e302ae053c84e92ab2b263f04a478519203a509480f4fc19c4e3e547f18845239620ec110874f1b9a511442196e1104a4474420882704de4f8c0a792ab2b263f040ab909d27562074390954910364d044058cdb2266540485593512a9e3bc43199671270214a428f8f36a7c721147ca8fe30e9e3734a2288431d46472cb708e27104a4474420881d104e09bc41d822110361aac3909341101657cc81a90f72266336c85592fb0c661b94aa78f4727c63e6a97dd4ef0f0a38bc97d55499c4e080caa49286a397472c41c4e0f82864a1a8e5c83b1c4e08848e588449c4f21146e694451f2a3f8c77489b5218e2a2486496e1106e272490d8e2723423f047078ba51d6a21045b48fef04e62f84413881f104a2b24744944f21b24b2c41c8a3d241a532cb68883b14a62ee4a748d572d4a3a9cb468b53235e48c4a1c92cf178238a4ac197052dfe30cc9758c209aaf383c5d289b5218e3e5454490c9106e486c4e48e27234221144128ac9289e3ad45b492cb241a5b44a6596e110823fbc74490d9177253a47f1883914a6207c413849f2af22f847e083bb0e764d04240881d298230cc6ab8cd51b4e3e7c5e68bcf2b321c2c381931119de3b6cb248fa29aaf21144138f95106e3f041dd881f2dc2373475a884104e653046198f8317724b2c529883b1c1e2e944da90c71512432490d89c91c4e46844128ac9289e2da490696d129963fbc74490d91aae0924a498e41255a33aa965d6e11d6a21047f78b69136a20dc90d89c91c4e431c7ca8a89219221144128ac91d1243648d0944f103e209c6e6827317c2383c5d28fc107761cec9a08481093e3f8c965820310763edca5592172da235cc1118a9d2622402c7f38ff509d6499ca1a96f3271a2ee47cf8c33225e4cb275ac8371f82211439d93411016127c7ca8fe30e9e1f74a2a883b104e207c4128eb51072539488c8dd09c1f39e441b4fc19cf2210a6e6cdcd1092207c4224dcd908a20947ca8dcd077621147e0959f19aa383c7f1874f136a431c54490c92dc22b24a36883b04424a34529927f23423a24a278827103e206c473881d295628f485f96ad25d248147f7805b17c23e3c5b48bb92ac251b441d82211f2a21147e088272956239c9a0880b1fc65b8494687cb1c1e1aac7518e3f25c6128c38a948f2b263a04a8e93329c7f2114b708dcd28da3f04707883b1f2a4a347f18221104e52ac90288e71d4638fc3558f8f00b6207c9a0880b0e9e336c855936702ae4eac0a7815325ca553c8a58f0f2a5634c415b921f25563ac483d536791ce3e547f18ea30e42383cb70928d0442209c902881d10364d0440587cb0e9e59ec9f9903503e24b9489980b926ce1e2c740863308d656547c9950b222955865d296d12c3630ccb6781572756053c0a9909d25ca3a9cab0811323b2020c0d88d232e4d5586b688f951fc63ba46108ebf1f7a2f345e795992ac22d4c385870319de575ab67c81f104e0884b3d931d03e20e541c396cf1d7e5434a8592aaad9f3414b6792c8ac37586c6f84f8fadc23734a368fc11c1e211441d8f95251a3f8c1108827240a2074473881b2682202c3e583bb0e9e1f74a3387370c624eac2a585471f1e470468b903524f64f6c9de8e2f1d96493469181b11c4a131c2139496a40b3e547f188e72682202c3e588410fba519c39b86310a96151c93d917ea8db3e545648dcd108a3f0466a93411fc63ba44da90c715124324b7088371392486c40e849f1c4e4684744944f10764a345298fb71b4e4ba4b36946d174a202c39d8481104e207c40d8eb510822da47f79205287650e49428e9f17722f849c883bb1c1e41c409094c1058a5a9491f922f2a3e01646b9913ca72330cc7cf9705179a2f3cacc90ff0e161c0c76d8cef28ae59249c8546d9cf220da6e6c845104a373442288430e422e8c7e0959f1c1e4d047ca8fe30e9e26d48638a8921925b84564883b04424a34529927f23423a24a27880b223a1aac7f5884116d258ec7f7881f1772549c41388e7103a52ac7518a3d217e5ab45f08e79139638fc6198f9f276227844ef946d1f62141c28284fd1d5641ec3148def2b2d38fe73c8f951fc63f04b70928d223a210440f805b04420e4c71f8f8f1a9e055c7228519291e336c855902d2c0a404c1a992ab27fe423c67d918c9b9b20dc73c88429b4f20dc90d89c925e6567c54489b5271a4ec46d38dcca47f41c48888dfb245e48fa7e0c8451f82211441296e128c64d044228e4325023e547f18a53280628f469b8be11076016c9bf8e0b056a202ca468b69103e4c8461995eb2b7e3bd48558ce9136a49fc8638f95151243245648e892342513c85f95a12d5a4ba4b708fef29962ee486e881f104e3f8c9028f9f1d7e35aca8680d701b654449ff4ef59f2a3f8c9a09463108a390c41d928114a626d4a018a3d217e34dc02d96e126fe0ad4a46881f264257acadf8c33103a206c41390c71512432493f91a11592513cad096ad16d2)) (q (ReplayFast.packedGroup 6 0x51ac8678b531d32497c42086610c621cdc3ee9067108e1d3c5d28ee9184242fc41c8b67153e489ca2796dd17724ddcb6291fd21d240bc3ca8793223e40147d38fb12ad24624b0192cf13924e5ca818da5244a50ba768c83d101649e4768915d2c3140be9b29683205d373640583bb0e6e18c47ca96e12c0620dca2a84812d3a4e0435d8dcd24c2366c7a15603ac0602e4190965aa44b497c5b391af147a20e4a1c922519ba35c4ae29426a46f0fac91b53d1a72e4f42abfc8370e7655fa92fd25f2cd2469c7ca96e10f761edc8fc8825108947e641d91f90406531471694ab2392485c9718d73108e20f4a618844a4bf497c4228f950f661f0441c85dd234e5b8473e901d27165764a8b87b72cd2209440f883b2392055442391c1227e3644859972f044202e402d883d016e3c44b2d95b110163b44a89909f234944fe7ca883b02aa0e3470696e104e220dc72d873b227e35ccac5910b1e565754764525fa4be2112764cec91a3255d2a8bd517108a3e543d987c1107217748d396e11cfa45ec3db87bb2cd2209440f883b2392211c88f8e211f2a1ecc3dd96e1234e209441d91c9107217743e08e7d22f6211c88f901b227659a40aa91c127ea0e3480e938b2bb21efc138873b20aa1cec7ca87b30f765b848d3882510764724423911f203644ecb34815523824fd440f87bf04e20d9c1ba933d2c0e3d84949947ca0ab3f6c82a836f05d64a4c18c92df2c625a0441e4e21ac3620daa8bc84524bf210c7ca87c10f6620e42ee9669234e5b8439086ab107647240aa884724be4704a80561b87763e54b70961b2a2e590299ec83d24f2202c240873b2cd23e540aa91c1223e4cf480d85890b221634710908d211638040fc86290c0a37746fe93690e263eaa993cd19264d469eb338844ab1735b4ac553a7ada24e9ca5c53d1a7a2469c9e055c7a1c240369e893c1a78240326d2c84718423ba46d2500da1863c96b348f24a82350ecb719411287151466a288529b4b469c9e893c11b495c76b8e883aa46b21241f58205246a51428e5c84907765302b34c3ed2cd22122a58d4b129794896a1c92252dc548d691a81f29c6721140578f5f1c6620da6c8cf9507d658f43a796e104e236441dd91cb2c8a3d84806940f2b8e0b0c914960321664bc4831957d1c5e3f6c9ab933b06ca4f12840d04f1f953bf642087370c623e5477e86bb0f765c5a96fc8390bba127c39d927910161d847ca836725823b446fe927b25be18bc84093691ac657dc89d8f3127415a5e3e08f94ac9f1c9cb2756dda1b24b9c66e8d712b8a5b729f6cf9527da5b82b74ccdd1ae25ba4b4b4ffd83e242cc0fc80b7017206b47fe9064a28b1c848a24dcd8ec21d448a64e278436413c7e551cb86420c8c1b69602ac8f3ba46114e879c6a3a1a7cac8451f2a207c424512f877644bcb234f959f2a472c1dd8e27108a37349a08fe315125b844da8ea321d6209441d8a531592088493f920504e609bc413881b103a52ac51e90bf288a055c0a7922f1d4e4aac6c8808320ae564c54e926122d24c14a3396ad26be467499a54679c4e3e548e58fe3108a43ac41d96e11b9a48141379445245e2ee43e58825159226d48638a892192294c93f91a1289e3a240ab94672c763a8c5d28b692da23d8c0418273029e3a9c1dd881f104e586c6198be11fde3ba48c48ebf2e0a5ac47ac828128ed4c165e791f10e161c0c2139304a8ef51dc5e054459f2a3f8c42290eb14a626d46e69445104a20ec7138221104e52ac51e90bf2dc2472c1dd9205103e586c619881d1036016c13782731fde2b248638a89219249fc8d0944f1d123a8c9a0880b0e9e4fcc0f890f71dc2393c5b4963b2d9e5b34b5689cb14ca299cacf920101ae5564a168579266a3c9c75d94d30c661ae4b03954f25615b3e5dc8dcd108a3e547f190eb104a2b244da90c715124324529927f2342513c744874f1c4e20ec110920500b65b8441393f31dc2393cb1d8b6903e252ac51e90bf23960eec40f961b1866207440d8be104de09cc7f78ea3174a4d044058ee929965b447b196cf0e4e1c4cb788b53184246bc9598ed32872584c9fd8a9d17825c147178f592abe4afc5e68bcf28ae38ec38594f51ff2533ab67cea3174a3734a2288451f2a3f8c8758825159226d48638a892192294c93f91a1289e1d3c713883b0442481402d96e1104e4fcc7708e4f16d25b445dc8e892c7643dc81a91cb0776207cb0d8c33103a206c5f082732682202cb67842d04fa0a047b884bf1d96389497d90830c665a9482690ab0dca553c5e793651d7e38bc96656cf977237344228f951fc6209456489b5218e2a248648a5324fe4684a278e890e9e389c41d8221240a016cb70882727e63b84727963b1d462e945b496d11ec6472c5f083bb103e586c61996cf295628f47f78ee916a646bc7de94392c2630845e0970523b23d64aaf96a522ea515ca4d8d6a9c9f20ec14f8d9d1c9d48167ca8fe3108a43ac9a0884122ba4812875c8390406389c41d814321d64a1a751cf9523960eec71388451b9a51147f1874f2dc23a8c35593bb0f96209440d883b223a0884420826f103e5524413881d2c363e6c0ab93ab029e48bc84e92ab2b26544477896710e2a523c766851927ce407ab38d3411016389c4228f951fc65b8466d95012156553c31995f72ce13e6eb7091cb1f2a) (ReplayFast.packedGroup 6 0x57c4b039327107938368d18e0d0f02468ca848e5a9f6720dc41d8f9502aa21148e08fe30c623eccac2863110920eec42288370e763e540aa91c11fc6331c162923929822034a3091c30f024824abf5585ab0a016442488450e7648e4788880d2c0e596ca7b8dd31c0e5702ac2c849108a20dc39d9585063257c4b0396a0ab0b20ec8e195850f015ace4228f95101a5accb18960aae373e547f18d0b107220ec3dd81552cd2294c42087cb0f6e1f04b8d8849267621146668ccf0e6e2074412881b238255ac66d91771085342e8d5883a9a7b207c424505d90860eec04390e320ba34f468591b6ad67299cb598a649c5702cc99d5327901646ac41c88370e7657f49938e2a9c1b3834ab356e995125ba2b28c6871e7d359e6b388432cd220eca1b96512b8d359e6b3881f1091359e6b396e11086457441c9669107605548e4838d26da47043e08e7919b620dc92790352a0241ea8aecccb199e207c4248f11029a59a4668965b1086080c412931d2b8f39e441b5303999e4c0aa77cf5f0ba607ca8e1cd73043620f48e194eea6774cec40595c7108218c4422873707d645744229401267621048a4880b2b8e0fac41d81550e6e4ed43b0831906420c8c78893d9201251bc9558e0310723c4c8969619272a17446bc515dac0e1f74330915d22fd4ceeae393b507d6211441e933b2c0e209491b533ba76a571c1f5883b108a4cec41291d6a677571c1f5883b108a05548e088412e3620f49da9291044218c439b80b91e221f7499d83d124560694848533b9e22211499d964519b6210a99dc83d1e222114374933b1de238bc7c681a503464b548898ea719b6210aa00d5c7276a4bb441d53fb9ae6179493a53479ebe12b490e504fa09e4d1a9dad71b106e4ed473c8842a76b20ec52993b49a1f1aecb4e53b5908a210433088372b8e0fac3db87b30f8220943dd881b103a4ed4422881d2b8e1eec41287c10f661edc86c83bb02aa210441b873f07d64be40439347243a49d41028ef3036620f405a8f5f1ae63c4496a8ea724721aec9258d0f27f62034afe965329a65454988848128023a1433f8deb1e0a42246e08db120463ddc83f8df51b854ed6b709573276a18c421b91771c4e4f747e5883d2c1a35cc8035291a09e48628bbc841106e211433093b5086e39e45d2873f22ee59e456490d91392486c4da929107d655cc0aa883923e2453c6b984cd03f23f647b88de921b22a2484d90c92cee4684a2796ef2b5a5bcc51e88410c623ba44da83eb16ce2f847b6963d18665ad49f88bb9153e5a8c71b918929a243f496790ff1c5137a641e88410cc245246f4514f8c62211441b873f07d6453c88f9683108a20dc39f915d101612048f7970ead0720f410d963d2d064ee49f896311ba9571e41d88410fba1d3cae38843108a207440f881b2cd23fcc7ca8205212e02bc7af88370e7e4eac7ca8205212e02bc4228843016a210441b873f1ebe52ac90b912f1ae620f48e193bca75720e49d581f91ae6086c41e91c31c8e472c35d969c9c8f4ef442055c790763fcc7ca95c71082391c41c9669040a52fc90b88372d3a20f2ae3c841108a1f743a78e472cd23fcc7ca8205275620ec97881f9106e086cb4e883c9c8f1aac4224ff3904a2112a78ca8929e141ee83d82b71fe55ba6a1c96e9282140fe81f8e469d0b0764b21883c9c534404714945d1d0a571aab9cf9502aa470442251ff8c6247fcab994f29acf359c6b653279f2a5b847068e5b2b1637e46b98f2b264d5b2641b84e52d92490a8d1cfe3223e1e2c9f891a29a4f349c6a68d5310a554160ad8cc9199a0faca8250d9ae3a599ab0fc83f16a63fbcb0f90d8a4af495c6fd54f1a9e2410cb3e535f939220dc54496ad26be42ecb76953ca9e32a24a7890392cf949261db92489fc7599c7f154519a963544a284d799072109cb338fe31af2488c6c58ec49adb210c35587212cce3f8c6b68d6f27c9599e422966725c620eab33d66724be210439b8f952582210c355872107da5b84b2b863110763bec41d925f10821cdc7ca92c110861aac39083ed2dc2595c23986311e8e1bf40aa91450632476caee86610fba474c8339392a28b3e5441d882502aa497c42083ed228a1f743a794c5291235cc10d91df1079451641292c1108611cc35587211e8e1bf492f884107da20e42ee91451b02447c75b927910763e5490c821b034e1d3c8175279907a49e48914efb908e0c3c1b986610fba1eec8ed8efb2e2d448e8918d9aa05f497c42086311b361f7481752c1a5824b8c41d52c1acd2599c41d92c124be210439b8f9504065b7ca5594c5243235cca8a8837107a120421c880b1fba14a4295970f24f657f2960d2c110764b8e253849f106e4b8c7ca966923ad4b06b349667104a4b0492f88411f2a20ec0aa830f2dc20dcc3ee96071df63e0412487370c625a148df925f10821cdc7ca830f10763e0431881550fba41e47958efb04363b7440f8efca37f20f48df8837044245747fe52c1a4be2104960872108e620e42ee8d81108e1ff4aa28f410d5618c437e8d951e354b06423883924be210439b86310cc21f743a792c120ce3b4492f8d071e5620e42ee962d108e20947ca883b02aa294c42091812432086c76e81a903564294863881f1b99431e7ca8155230248640d490a517c230cc0d3821b159226d48638a3d1d26))) (q (q (ReplayFast.packedGroup 6 0x20ec5298e351a225b5c8298b532c3e46aca938a3d23fa3a54a5896231e425b1c86c96ad2da246bca519439259e50bc8e650e1907e3f8c42290e1106e0fb4a749347107553a6a78949d108543868708fe3108a209405794e9107553c642288251fc620eca789669243953c642388451fc6021ca78950d1e6936be6d78a9ea1c308147f150eda1da4382b7ed6fd108e30847749723220a4032b74ca892d5a5ba28e6d6692399528e7f594a2a1bb2ee486e5249acd220940fb51ab908e46ac9248ea0a15f21144738845104a21149d387212cd23e549d388450d5638cc90e883aadaf4e9c422871f0cae1aac7ca8825040a38cca74d669212d413e1f5904ea1bb4374a748feb2dad537ea6f90af10793d8e5d28bb91ec553c610294f0a74f59a49d388471f2a210c4228825010e0814a78950d1e6a425c41d53a7a74e34f442253a7a74e209442253a7a74e3e54b3482051076425c05788371086211439d8ac92e3a2a249cb8a3d1d2a43246888a532c463a248d0944f139252f4b5692e91ebe02d44738be11b762e94a578e6319a258dc161950d2cb62d448e58d2d21c647a45dc96b92d95398e4218f952cd220eca578205212e02bc41b8481108a1cec564971d15124e5c51e8e952192344452996231d124684a2789c9297a5ab497480b326763d7c05a83bb010e2f8497c8ba51e6a398c91792571a262a740fc93fb1842581cadd8ff92a2a479c5dc95fd2ca649a4343938d16d259b4a1d94112da24a14b7c53a79592210cb8e8a89272e28f474a90c91a22294cb118e892342513c7ca9669040a20ec84b80af139252f4b5692e901664cec5f08845174a20f4a76945b1cc630ccb3696372a1a3ba49d38b51184252daa57c205212e02bc41b8481108a1cec7af80b501665c741dd94af1866472cb3191112ba20b0c35d95fd2ca648bc3bf93fb2112479cb215397a72e342c7ca884322e246e4423808707764adc75f8043041e492c41d81432cd252ac84b915727964c0c11180b505864cecb2d8f831a5a353487195d323ee0aec81b5171904a211275fd669272e342c7ca88431d7e46e46dd8d111592083c9258a8917c22e9441d8a531c6a45c40a19097242e27248ab80b5153a59dcb1b82c3225e596c8b491a11d122d446198d2d289e438c9738bb92b5245d49af91249d7f209442256cbad963afaa5bcba52dc652dc74f9285259e43929cbcd3d10894496b659124a1cb43949cb520fa59e2f047ac93d0a81f503c4128844a81f20f4a078f95241e39e441b540f908a503ca1b838d04e248648c08f5f1cf2336c41b924f1c3a55f2731d21d043602cc73150c59076211439b8f9507d605548e08cdaa1c3438480690c52c8e440c7e252a7a54e560a899d1331fc558de6658cd12c6d4c0e66693029b7708148d58dbaae3b5c74b3350c5a18a430a9afd27f26bd4c7e98f8840a9db20eca768fb8a4af46ac92b5235a9da48d2750d1ab1d413cee3aa8f3a99b7336c422550daa1a34f2b2dd4ed2cb553c68d593aca39753b48e55635863253b4b1a540fa9da503a95bd1ab256d4b4ea7692d2a29b53b48a6511b858a53b488d50d9a1b253c2a08d41129a14be68d592f8adf347f4b7c5673a3423a24b395397a72e43a48778fe12187430c7924e3594a643645448e34a3575c74b3352a7ae3a599a947cee91fc5430ea7690c2a7a353b49e84ebfa9da3afa806d4ed201944bea76912ea18b53b486250efa9da43ba8e6d4ed23995be6a7696f8a24b53b475f5663a9da598ab1ed4ed2c793baea768eea9ec353b47b0514ba9da452a96ad4ed25a948e6a7692389f073e0ca76c81f108950be5dc8feb285d490692094ec9a175c74b3356e9a35e5ba2688c83b1a2220944224d119a22342c41f8845224a59a490e80af1ebe527441b4d11a24a210c0438ba51a22299c532928f03324a9c8d58d0b16a2294cb8e8a891c6a3a1c10296692b3e21145f08825103e2b244248e9925f252bc1dd90971a2602bc05a80b31a6a3cd441b89c91d4e4acc78891111a6234b498996771f0641744238c211866417c68691a11a8e0bc4ad4941919e2513c9929451241a593480a92e729c13446688881f10893446685883f224a0814b348845104a425c05780b51ebe20dcb03949d108634448a54d0b9a162112688c81f10924494102971d295e4be441296692496344c68888391ec24c74a779275235a20340dc88371ae654a441e4d0ba24a5c74102881f1092342c41d9669224a2094b599275043620f4b8d880b14ce3d7c05788370e7654546be8a65251e35cc78256b3a24a5c6c0578837016602d440f8849107648bc0a78e792c6f210c7539636ae3720948929669243a20ea685c6ab0d76210c176905ca24b44946858839107659a44248f9502aa21148e096e12e3609c47f187bb14ca299c2b987b7103a209440d96b3230602dc05c96411e2238bcb03960b1e964d94b0d8d672be55ace6858839107659a47ca8155108a470440d96b3103a1f043db87bf2dc25c6c1388fe30f960e343dd91ad268a567c41b918510863ecc70696691a1620e49a291ad2dc23e547f1883b0f765c6c3db8849108a207440d815523825acc3df8837230a210c7d9873b104a1f0413887cb071a299479581792b1607c48d18fb90632581c9934e0d9c1a20ecb3488491f2a055442291c12dc25c6c138838d0632) (ReplayFast.packedGroup 6 0x28f415a82af27be0fac41d93552ae605549fa8fef0776453477591cb25aa0c841918e0320125a0441d8ff9153a071499f5681907a4a441039680a17f2ee442286bb1592342c5448e3514a626d493f91a1289e3a2468890bf2d5a4ba4947924918422f8441b89c91cf2486ca4d8ba527621c9cb368b5321ba48c4b7191fd259e2f04932963d1a1e2da495396fd27a242e46199635153958f65648d1114a626d493f8d0b151242fcb5689c9106e486c9d896e3251e0fac9248c2117c220f454f963d229544ae1f58d0b077620ec70d82032102088c8954ff998664a3c9248c2117c220dc73c8ac91a162a2471a8a53136a49fc8d0944f1d123444b3c96ad25d22e947fc938d2cda52e47b191fd21d2486c4e48feb0e9e3a0ca1c8e9f259e4f449838e5521f22d4c5b4949f2c4d493e7f593550e9e4cec1f5883b2ae638ac138838d1fde21141dd924f24323f6410188390f965b24715933b04e24d545dc8ac9108a342c5448e3514a626d493f91a1289e3a24688883b071a48641018a3d217e5ab49748feb10721f2c1f59573249e336c5d2874f251e05547f783bb249230845f08f2b00a6016402d951524724b5441b89c903e21aec753921b2062582ca3d9655276202fc393872b22ea3e1c5a995271aea5b8c91891fd22760b2c5e092cf29fa3d649aa933b07d620ecab98e2b071a09c4422924f19b605541dd8feb1dca4d5499d83eb107655cc715838d04e221149278cdb174a2b246858a891c6a294c4da927f2342513c744928f02aa4fd47f783bb1a2249246108be1177236bc9aa933b07d620ecab98e2b071a09c4422924f19b63fac3a783bb0c62367402c8ce1017220dc6cd88450cc220ec1c68271249e05541f586bb1a1e4a4cb00883d204e575410d81d506ce4d740dd8f609b373bac8e59261101a366c72e883d1c5e4cfa6cecfeb0e9e20ec0aa83eb108a0eec96a8f111d4e3674b209063106e068c68791609b5f2da46d78ac914a64d544da927f1c6a21146858a892ce62da45dc933b07d620ecab98e2b071a09c49278cdb174a4684a2781551fde34449248c2117c2332c02c8ce101723cfc7a894f3106e59e4b5694cb2da243748fe8d510d7651ecafd87271aea53b4a2d82c71866515ca1d8bcd288e4f226d7d23925aa3c446d78d4d0d763f241b7947b107228f41ba83710e4e42fc5a996ad2dd24b9c8fe94bb24b20bd417b8f7aa97749246108be11592342c5448e3514a649fc8d0944f29763a7c96792651782344441b89c92436537c95394572dfa4f4487e8c3322023414b554ee5ae5e07c477288371ae620f48ff931110161204afd93810d76472c80192609eb33d6493281b127a23bcc61990251be653b475c878f1f455b26a7996c917722b246888a53136a49fc4228d0b151228f485f96ad10720fac41d957319b62e9471a91a1289e3a24947924918422f8435d82c328f61c9c5a992e723fa37e46649009106e272490d95fb276248c441e8a9f2dc64b3c7b6963d24ca452a6fcc2c3108a1aec7f588390f961d3c1f5883b071a055491c8ea7101a37e43748fff107a120441b9697044257cc79792fb2b12447ab64d14d1dd64b54190832306ce203480488372d2e5b2441d838d29e620e41f5957302aa3fac422821b26b2337c9318ce12b12583c7ed964f223d5b2641e84812d924e04a7b87910f1e447c72d87012af23e8a8a5ce551866452a7ffc83b04363ffa90cc8451076493c7f5874f07d655cc0aa921925e207e441e88371ae6202c24091ff1cb64c4488f94f787d621141dd95590dd253dc35d91cb25aa1e147018ed69aa30fac1dd8eeb239649846a88d391a8a39a473d8ec6a67f086c93153559c564cec138883b02aa0fac42283bb010e4d54976933f256e414c90e930324ea20f441b92391ebe4b546b98223101a1aeca83965329a618cc37286e71fce5944a8a533b9c5620ec7ca93a7040a4cec97c9669212d4be641d905325f2344c75387611de60bb46dd8205108a342c1dd92491fd63d7c0598d351e6a02bc6968d31106e552cab68ea5253e4fa436086c31e994fa69f48d5928f54cee9d38f951c56211441d9669243a3d848a6940f1ebe02bc40686bb106e534c39d86c528f538ae41d8feb1c563fac99d82c5108a020c6678ccd10820eec41d83eb02aa4b4c8578eeb201255cc8e58761218a203431892611b3620f410d8d071cba0da4795956e9c573e5471596692439366e4228737106e3fac6cd848128aa561a924c83b1fd60edc9248843274e0c3cb3596e123924b4c162933aacd759ac92493a7275a210ab35c83b2cd601646639249274e3324800923502b2332c8e4926d2dc159ae7f58cc7267548d66638feb267648d492493a7239220ea91ad249274e5b84670830f108a210c4129234a49320ec92496e11f2a43148e48840a493211473c8837107608140578221249142be41d8feb07d642ba973d2e72cd64372b09cbb92c254f2694790e916a62f84a2b93c917823d649e8945d184243b49f69386a2974c1c9e853ad840a0fac1878d0b010e4eb48a554bb90822da4a5d5613ac265bac8c454bb907e2d4ca5d50af9c5648727f5c83b1fd6211485794f110861aac7f192ed209e20dcb4e883c9fd753c44218feb177243845d18fe3184621146858a8917c221045b48fef2dae21048708847239220eab6bc8251592)) (q (ReplayFast.packedGroup 4 0x56346769530a51f4a3c41b88452dda48849798f6d27be3a9441e8e111c7612046a093811f8e3caca79528fa51e28f451f8e1b04064204895943d035e49041118d4302ca40fa947d33b07d6493c16291cb18664d54947924918422f8468580831076333c6669009106e39e47158fef15922a2471a8a53136a49fc8d0944f1d123444b3c96ad25d2486c4e493b12cda43748fe90e9174a52e45dc95f922363fac3a7957302aa38147fc8f2b077649846a583eb101a09c441d821b25220f3c904957d26ae3bdc6a88f3e9ff320f454e8ff91d0654e4b0994392b32483a702cc33251e49246108be1159221146858a891c6a294c4da927f2342513c7448d112cf25ab49748837243627249d8966d21ba47f48748e79174a52e45dc8e0510765454a5581f1107233e4b4b96211ff23b6441b8feb108a4714aac85991e7637f276cca9f1db23a0c8ba96132872483a7fcc83d153a3fe2927d35526760fac7158fef077620ec92782af056a4f7c8958839147a3bac02c805b217e4b52775ce2b2676493c8958a3d1072342c15a82af27be0ac4159935507d620ec0aa93f504e20e347f783bb1dd60b0c85f972f04424024b3d92f101723f5ca828ea51a7e081c91c8f8b1f120a1c1428085212641840d88e7910a6349c17b90109dd738ac99d924f2256) (q (ReplayFast.packedGroup 3 0x3c4432b92ed106e210c8a686bb2d1938ce3558e32a74f3facb70883f107621149d39669243a3d7c057949d106d3faeb348feb107648740578837267639e44214feba676210c41d8feb108a3e54862872102aa21048e0838d04e24d54a62972f0442016cb2092f1107202dc05c8e2f1fb23c4466d881b0e9e503c855952b0e7244cc405931f0f094d5699d88431cf220da99dd33b07d620ec9aa95731a1605549fa8e2b04e20e341dd924f198e33346678083058a446cb2d9009239620341b388372bf239e4930928f07d620ec138838d02aa382c15a8053212a53ccb4b8e271fd6211424095f72b0d389e41e8e2719be) (ReplayFast.packedGroup 1 0x8451a7a3fac41288449fd720ec4228feb107e5b849d383eb243a195c981871f1c654c0e9d383eb1fd620fc422883b2dc20554981921d016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000800000000040002000000000000000044000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000800000000040002000000000000000044000000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000800000000040002000000000000000044000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 90, 157, 174, 215, 231, 235, 251] 0x800088000800000000040002000000000000000044000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

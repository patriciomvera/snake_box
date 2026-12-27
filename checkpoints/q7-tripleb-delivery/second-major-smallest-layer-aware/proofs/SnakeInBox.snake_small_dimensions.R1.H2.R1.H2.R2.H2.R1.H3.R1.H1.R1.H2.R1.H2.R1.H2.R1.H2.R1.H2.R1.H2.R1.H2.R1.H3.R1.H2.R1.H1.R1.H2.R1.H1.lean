import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x10815d) (leaf 0x12c651278)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12e8ac)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x161ebc296)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x144681286)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x110619430)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x63e)) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xd2d9e33a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1386694d0)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x105e04262)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1776e75cc)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xeadce252)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x150e9a28c)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x138840)) (leaf 0x1be3646b897)) (.fork (leaf 0x17e2844f897) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(finish h)⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xcb58f240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x133e6027c)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xffdf825e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1696cb594)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x128820)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14968b514)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x115623444)) (leaf 0x1b635c69853)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12581a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13de744e6)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10ae0e41a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xf25dd256)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x15a6ad292)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124e42274)) (leaf 0x1c23646b859)) (.fork (leaf 0x14227c4e821) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc758730c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13065927a)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfcdf23e2)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1656c3298)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe2dbe24e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x146685508)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x11361f26a)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1ba36c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xd65a5348)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x108e0a264)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x17e6f52a6)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xee5d53a8)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1488e0)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1398c2)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcf597242)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13666527e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x102dfe260)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1706d929e)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xe75c738c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xdcdb2362)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x14167b4f4)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x10de14266)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x18ff1862e)) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x12d82a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x104a07) (leaf 0x15e6b5294)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128649276)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1822844e891) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 23 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11f88e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13d84a)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xfbdf025c)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14c868)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe0dba372)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x145683504)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11161b434)) (leaf 0x1c234467851)) (.fork (leaf 0x1b22844c889) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xd4da2246)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x107607262)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x17aeee2a4)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x15369f28e)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x11ee36270)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17e27c4b81f) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xcd593242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x134e6227c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1308b0)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x16ced229c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xe65c5388)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14be9028a)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11762726c)) (leaf 0x1ba35462855)) (.fork (leaf 0x1422744d81d) (leaf 0x1f63ac6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x142854)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10ce12266)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x15787e)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf45e1258)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14a8e4)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1c22844f891) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x120890)) (leaf 0x1131a5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13e8cc)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xfedf625e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14d86a)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe3dc024e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x148689510)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x114621440)) (leaf 0x1b635469853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd85a9248)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x141852)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x109e0c416)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x181efc2a8)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x157ea8290)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122e3e272)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14227c4e899) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd159b244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1376674cc)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x103e003fe)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x14224447889) (leaf 0x173ee02a0)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1298a2)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1468dc)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdedb624c)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14267d4f8)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x134838)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x10d197) (leaf 0x2b9)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf85e925a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b866)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12a64d276)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1c22844e821) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(bitC h 10 1 0 (by decide)),(start h 4 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc4d82302)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12d653278)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xfb5ef25c)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1626bd296)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe05b9370)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x144e82502)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110e1a432)) (leaf 0x1a233c64851)) (.fork (leaf 0x1722644a889) (leaf 0x1de33c5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x123896)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1408d0)) (leaf 0x1ca31452865))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x106605262)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1528f4)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12a824)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1478de)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x11de34270)) (leaf 0x1be35c63897)) (.fork (leaf 0x17e27c4d897) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x121812)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13466127c)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1005f93f0)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x14e8ec)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe5dc4250)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x149e8c516)) (leaf 0x1131ed))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1368bc)) (leaf 0x1ea3646a855)) (.fork (leaf 0x1422744d895) (leaf 0x1be35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13ee76282)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1338b6)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1887092ac)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12c8a8)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x15b6af292)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x125643484)) (leaf 0x1f23646b899)) (.fork (leaf 0x1c22844f899) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 22 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 43 7 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xc8589310)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13165b27a)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12f8ae)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x165ec4298)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe35bf24e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1448d8)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0x113e2043e)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1b62744d893) (leaf 0x17a2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x124898)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13be70280)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x10960b414)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1548f8)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x12b826)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x156ea6290)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121e3c272)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x122894)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x136e664ca)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1035ff260)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1508f0)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe7dc838e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d693524)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1f63cc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdd5b3364)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x10e615266)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b5)) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf75e725a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x15eeb6294)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12964b276)) (leaf 0x1f636c6989b)) (.fork (leaf 0x14227448821) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 49 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xc6d8623e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xfc5f13e0)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x15226444809) (leaf 0x164ec2298)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12789e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x145e84506)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x111e1c436)) (leaf 0x1a233c48851)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1ee35c5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd5da4246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x132834)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1538f6)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xeddd4254)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1546a128e)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xce595242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13f84e)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1025fd260)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14f8ee)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xe6dc638a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14c691520)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x17a2744d81d) (leaf 0x1ba36c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x140e7a284)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x10d613266)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x18bf102ae)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf55e3258)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x15deb4294)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13b846)) (leaf 0x1b23544c859)) (.fork (leaf 0x1c22844e899) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xca58d240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13365f27c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xff5f725e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x168eca592)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe45c124e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x148e8a512)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x114e22442)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1de39c578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd95ab248)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13d673282)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10a60d418)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x184f022aa)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1498e2)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a844)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1822844f89d) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xd1d9c336)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x137e684ce)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1318b2)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe9dcc252)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14fe9828c)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x11be3026e)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xdf5b736c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x142e7e4fa)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x2bd)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf95eb25a)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1616bb296)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13c8c8)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1101a1) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(start h 6 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12ce52278)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xfadee25c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x161ebc576)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe05b924c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144e82286)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x110e1a268)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1b22644b889) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x123816)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x140850)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x105e04406)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x152874)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xeb5cf252)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14785e)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x1388c0)) (leaf 0x1b235c63897)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xcbd9031e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x133e604be)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xffdf83ee)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x14e86c)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1288a0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x149e8c288)) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13683c)) (leaf 0x1b235462855)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x12589a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13e675282)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x133836)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x1568fc)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x15aeae292)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x125643274)) (leaf 0x1b235c64859)) (.fork (leaf 0x1822844f899) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 22 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 43 7 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xc7d8830e)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xce19431843) (leaf 0x130e5a27a)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12f82e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1656c3584)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe2dbe37a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x144858)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x113e2026a)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13e2744d81b) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x124818)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b66f4dc)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10960b264)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x154878)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xeedd63aa)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1566a5290)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x122814)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x136e6627e)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x102dfe3fa)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x150870)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xe7dc8250)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14d69328a)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1de3ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xdd5b324a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x141e7c284)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10de14426)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x2b3)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x104131) (leaf 0x12d8aa)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5568)) (leaf 0x1f63ac6d87b))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x128e4a276)) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1c22844e891) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 23 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 1 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xc658523e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13d8ca)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xfbdf03de)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c8e8)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12781e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x145e84286)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x111e1c268)) (leaf 0x1e234467851)) (.fork (leaf 0x1b22e44c889) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd55a3246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10760740c)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x153876)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xed5d3254)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11f637270)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 17 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xcdd94242)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd219422825) (leaf 0x134e624c2)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x101dfc260)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14f86e)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe6dc6250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14c69128a)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11762744c)) (leaf 0x1ea3746a855)) (.fork (leaf 0x13a26c4681d) (leaf 0x1b235c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xdc5b124a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1428d4)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10ce12422)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1578fe)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf4de2258)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x15d6b3294)) (leaf 0x1fe3ec798eb))) (.fork (.fork (.fork (leaf 0xf21642a819) (leaf 0x126e46274)) (leaf 0x1b235464859)) (.fork (leaf 0x1822844e899) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc9d8c240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x132e5e27c)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xfedf63ea)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x168eca29a)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe3dc037e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x148e8a288)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x114e2226a)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1b62744d81b) (leaf 0x17e2dc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xd8daa248)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1418d2)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x10a60d264)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x15587a)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xf0dda256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x149862)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12363f272)) (leaf 0x1b235c6a899)) (.fork (leaf 0x14227c4e891) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd1d9c244)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x137e6827e)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x131832)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1518f2)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0xe95cb252)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f69728c)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11b62f26e)) (leaf 0x1b235c69897)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdf5b724c)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142e7e284)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1348b8)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x110197) (leaf 0x2bb)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf8dea25a)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x160eba296)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13c848)) (leaf 0x1c23746d89d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 16 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(bitC h 10 1 1 (by decide)),(start h 5 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11f80e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12de54278)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xfb5ef3dc)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1626bd578)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x145683286)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11161b268)) (leaf 0x1c234467891)) (.fork (leaf 0x1722844c889) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xd45a1246)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x106e06262)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x17a6ed2a4)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12a8a4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x152e9e28e)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x11e635270)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1be27c4d88f) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x121892)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1346614c0)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x130830)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x16c6d129c)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe65c5250)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14585a)) (leaf 0x1161ed))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0x116e2626c)) (leaf 0x1b23544a855)) (.fork (leaf 0x1422744d88d) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xdbdb024a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13f677282)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x10c611266)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x188f0a2ac)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf3de0258)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x14a864)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x125e44274)) (leaf 0x1f23646b859)) (.fork (leaf 0x1822844f891) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 44 0 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x120810)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e84c)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfe5f525e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4586)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe35bf37c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x148689288)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11462126a)) (leaf 0x1b635469893)) (.fork (leaf 0x1b62744d88b) (leaf 0x1da394568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd7da8248)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13be704de)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x109e0c264)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1816fb2a8)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12b8a6)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1576a7290)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12263d272)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xd0d9a244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13766727e)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1035ff3fc)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1736df2a0)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x129822)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14685c)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12681c)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14267d284)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10e615428)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x2b7)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf7de825a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x15eeb656a)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x129e4c276)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1822844e821) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(start h 3 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xc758723e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12fe5827a)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xfcdf225c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x164ec2582)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe25bd24e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x146685286)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1358ba)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x13e2744d88b) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd5da4346)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1328b4)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x13625449883) (leaf 0x17def42a6)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xee5d5254)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x148860)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x139842)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 17 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xced96242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13f8ce)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1025fd3f8)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x16fed829e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xe75c7250)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1be36c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xdcdb224a)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x14167b284)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x10d613424)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x18c7112ae)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf5de4258)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x15deb4566)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13b8c6)) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1422744c821) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xcad8e240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13365f4bc)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xff5f73ec)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1696cb29a)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xe45c1380)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14968b288)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x19e1442780f) (leaf 0x11562326a)) (leaf 0x1b635c69893)) (.fork (leaf 0x17627c4d88b) (leaf 0x1622bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd9dac248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13de74282)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10ae0e264)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1857032aa)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x159eac292)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a8c4)) (leaf 0x1c23646b899)) (.fork (leaf 0x1c22844f89d) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xd259d338)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13866927e)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x105603262)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1776e72a2)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea5cd252)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15069928c)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11c63126e)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14227c4d897) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xdfdb824c)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x143856)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x110619268)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x2bf)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12e82c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1616bb574)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x12be50278)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16629c51883) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 45 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1002693cc6101f2040c3858427080134962a485c69a4704bc3ae81289a43173c3d385cc9a3f18cc31a8c569a3b0bac07f80cd0249346e16b82ae9a33181c30587229a2f0b64372870a9a1f175c6874d158bfa17e43914d138db2150c33c865c9a2333f42d98d0f8bb6316a686c17b18a9342e38384890f3a120a684c21704521c543698d0297471c2c38b82af1746043a683c08d011e3162682c6d70d920ada681c52d1a0319b43254cff8af21c3a67ec7110b5e310c2d94cfb838a070c62a4cf9836606e462c4cf796e22e02653cca713b533d665389d899e7329c4eb4cf1994e2752677cca713a5322e64588ee99db322c4764ceb991623aa674cc8b11d1339e64588e698f731ec4704ce598f6237a671cc7b11b9338663d88da99bf31ec46c4c7998f2230a66ecc791181336e63c88be99b331e445e4cd798f222ea66acc9f1165334e643885c99a3321c42d4ccf990e2162666cc8710ad332e649883a991b32344154cc9991a20a2647cc8f1039320e647881a9933203464c8c830ffd331e64c87fa998b1bf42994cc38dfa14c2660c6fd082d32fe3808376997b1bfc05c4cbb8df602c265cc6010e2532de0b2852f0e2932d63648361099d32ce2a5865a9963107c2434caf8916102c2344cad87ce0fa43914bb397663152655c0850e0532a64f6854d13dd329e4e78c6313a132964628413118d328e0248046973b1c340c28b9d0319328638284690efe119a63fc833106a0d8c3844c79916e318445c4c7b91aa235c644c42b0e0d32164628751118d320647888f318fb032438284470e0d322e4718c6911c9327645188a10e9621da64bc88b00f6223264fcc9f113a222c4468c91193e3254643889d192e213442e886f193e321c649889d192e227c441888510ee21ac42d8c9d10953246430874910c5325e446888b10861d044224c9f993e325c643885f192a21446488841191a20c46458c7d190232146448c7b18f22dfc5be87c098f331e43e74c7b98f61f72644cc890fcd321664287f4990332044024c7d98fa2052645cc8b1045325e6438c9519263234647887310ea2184431885d109a213c4218845107a20ac40e8c97190631fc3fe87ff0ff21fb45fb87ea992f2034403880900fe325a64fcc87192a324c443888910ee326c437885d109e327641d88330e7a20d264dc87710c21d144314c9999321fa462e87ea993331fc3f64c9787861c0a643c85318ce215264acc93192220fa649cc93192a321c6418c7f101e204440487fd0ffe1fe43f68bf50fd53256647881e992732344164c919922323c6458820992332344174c8f902e319440c4c8d904a317c4134c8b98fa321c4094c7d990231f44014c81990a32043f94c85991232143f24c899912322c5be8b7b0f7d322e63c87cc991331ec3ed4c8798fa320c4004c7d990231f43f84c81990a32043f14c85990a321c5bd8b790f79321e63c87ca990b31ec3ec4c8398fa31fc3f74c7d990231f43f04c819902320c5bc8b770f75320e63c87c8990331ec3eb4c7f98fa1f7c63f8c8116ea2dcc3db4c8198f21f1263fcc7b0fa531f663e8c7f16ee2dd43dc4c7f98f21f1a63ec7d518f71bfc3e84c798df61f0a63bc0090efa002a63ac0090ef6002a639c0090ef2002a638c0090eee002a637c0090ede002a636c0090ec2002a635c0050e66001a634c0050e62001a633c0050e5e001a632c0050e5a001a631c0010e56000a630c0010e52000a62fc0010e4e000a62ec0010e4a000a62dc7010dfa1c7a62cc6ff0df61c7262bc6fd0e021c6a62ac6fb0dfe1c62629c00b0df20022628c6c10015313e35f800a989b186c0054c4b8ac2001a624c55f000d311e2ae8006988b156c0034c438ab2001a620c557000d30fe2aa8006987b154c0034c3b8aa2001a61cc54f000d30de21e8006986b10ec0034c338872001a618c437000d30be21a8006985b10cc0034c2b8862001a614c42f000d309e2168006984b0ffc0014c238716001a610c389000d307e1c38006983b0e140034c1b8706001a60cc381000d305e1bf8006982b0df40034c1386a6000a608c3510005303e1a78002981b0d340014c0b8692001a604c347000d301e1a28006980b0d0c0034c038682001a600c33f000d2ffe19e800697fb0cec0034bfb8672001a5fcc337000d2fde18a800297eb0c4c0014bf3800e0c440024bf1800e0c3c0024bef800e0c340024bed800e0c2c0024beb800e0c240024be9800e0c1c0024be780060c140004be580060c0c0004be380060c040004be180060bfc0004bdf80060bf40004bdd80060bec0004bdb85ee00225ecc2f500112f5e170800897ab0b7c0044bd385ba00225e8c2a900112f3e1538008979b0a940044bcb841600225e4c20900112f1e0b88004978b05bc0024bc382da00125e0c15100012efe0a78000977b05340044bbb829600225dcc0c100092ede05f8004976b02f40024bb3814a00025d8c0a300012ebe0508000975b027c0004bab80ae00125d4c05500092e9e0298004974b01140004ba3808600025d0c04100012e7e01f8004973b00f40024b9b804a00025ccc02300012e5e0028021000d2e56002801f000d2e4e002801d000d2e46002801b000d2e3e0028019000d2e360028017000d2e2e000801500052e26000801300052e1e000801100052e16000800f00052e0e000800d0005) (q (ReplayFast.packedGroup 6 0x39de32787149ceb119c3824e7388d21c12738c4630e0939be32887149cdb06b43874e6b8d8a1c5a734c4c50e11399e32387149ccb020c3814e6385621c5a730c3d10e05397e62f83549cbb0f543814e5b87961c0a72cc3d30e0532461e7870298ef31dc17c4e1f98c212d407c840108461c2a725c0330e19336e66d8e4b1156327445088a3115a0f84381888d112221ec70f886100d2218a646c86110c60e8c3894e4b9c963234446888b192232344458e4b1cb2387c43e8865199a382c63f8cc91906386c66387f70e6e1fe2648c87710f6324470f4e5990c2017c4314da19526368454a4e578e120d8436484130989395607187049ca7249c24989289ca331dc17482f89c9f021c3814cb18e0e122c6584c298e0e342c614848f18b5386e70d880a991b323444a4d559aaa2d22726cd55168d392e646889698ff31fc41b4e0b9c16211a724c4a30e0d2e7e386802f173e061a723c70906be390a722c4810e0d390e38484e90991390659586b3165938fe52181bb148938f64bc84ed12f538ee38484e70816133271cca930bba2a525e1c70d030a2f0c0c34e37894203bc62d8e3598d63162719c9b519aa26ca718c987131225e44bd896d0ebe2592717c4d70e1538b60c4870c9c5718043868177030938a614e86b90e1d389e386818d0e6a0622712c5d90baa1c8a68dcd1b0e2d388e38a81611c430b141184c998892112c62b4cd5828e0524385851f0e05325e09b8126993704dc0938c87820203fc62a4c9586e20f2a649c707085236b264fc1e90bba1c42668c715042e09fc1184cd398ba0c5a63cc453089e315a63dc709099a1e642644c8b88121312642c70b0842139c26d4e1d9c3a32146458c7b19ba234c63c8cd319a2327c6498c95190e22cc45088b510c2326c64b886311460e9441a4c979076213c64b886310c2228c4508843108a01dc1df8702992f2174425885b10e2220c64b889899a333444358cd5193a21fa669ccd5193a334c441889b193e22d2642cc8111f93876488890f1c3a23fc64289009c3b33744678ce519da323e64088fa99bb33746478c8d113638746698884991f22c464688951116223445788a30e9a2282646ce1d110221fc64d8e1f999e219a70ecccf19a221b2667cccf1c3a387c6468c8f1c36326270fcc7f1071387670588489c371c1c70d870310120ccc4034e1b900e369c4044e19938231b44e14e1793f631ac4fe4e158e2628242b98a0a9bc71c4c562860f1585384e3868e131bc61c5459186a11649384e3828b2305222c926f1cb231b5e2c926aacd55168a375c5a14d558e2a35545a28de3168535566aa871699972d8463a8b629c232da463b8b6a99a733444388cd31c1632544264cd199a2384463f8cca9c23382c4254e0f821e1c2a706c4110989382e4218d351089382645088a307ea0fbc62d4e07947a29445298a43148a28dc3b58a2c9c0b316c701cc6718b1380618f846a9bff107c2424df98b0237e26fec6ab0d2e1a4a6fdcb0904b62c2a6fcc58718b537de34d86929beb0e3c18e83169be7322469a84d5021d37c66958c569bdf1c1c2418c291816316a6f6c7150c9a1e8c3274deb8b5a1c426f4c4c30e1130a63838dad1852120a6f3c1c1037a31626f2c97912f613ec3844de3858e375c38a4de1856a1c5a6efc51507953776313862918ad376e23287049bb316643894dd78daa1c226eac703079e371c6e9c3db18b52f16386818d173a1c5411c8231178a2ee462c4dd18a9617426e7c5670ada315a6d3cda70e0d3736030806318a9372e113822518a9372638885b30f4616d26e3c703079e305c1e54dc599f2061a6e1c5af0e21370632487149b7f174469d85c69b7b1a6c34f871502c206126ddc3f107e61c8a6dcc66f0cd619a43368c5b07d60fb43914db7961219c45854db58bd617b462d4db38e261e4c2fb4db189361c8a6d7c28d0e1936b623f87069b571c5412b80ad046d36a6386871119fa16bc65b8cc49b4f00ec19a870e9b4b0fdc1fc87229aab2d0c5a28d550d961c426d1c4870f0212126d0c5e90bc6316a6cfc6730cf21c8a6cec62f0c5a315a6cdc1af0e1d366649689409b2f11046954d958ba21e2c2e54d9381121c0a6c8c5b70e21363e2e8878d0b9d363612e87209b17109432d4d89966631c459a4d878eb2049a6c2c7030286022a69dcc1b1a75360e10b82b89b032c24585867d0cfe316a6bfc08b0e0535f63068d209af7145c28d8caa9af3084438a4d778e061cfc0424d75888a1a4a69acd3506e61c0a6b9ca6714f535c65678c6f15a135ae5a78d6a9adf1db415b4d6d842e0ac26a7cd4f16b135ae6a78b569ad319ac33487229acb35941e84d678e0a11cc23e84649acb1e041e94d638e16040c38484e709c135862068c5a9abf12c42004d5d854602ea6adc48d090d356624684910e45355e5848259161535565a182cd1689354e2be87850af535462f287229a9f2d4c6398b549a9b1c0c1e5878f0799352e30485ce9a9303e40924d478a0e1c226a2cc1f185e316a6a1c47f0f3e12026a0c3b30f1e0ec269fcc2118b534f638284630f3e118269dcc4b18b5344668887109a731c3c69b8767035d34de0d8870e9a6b01441ba870a9a670acc38b4d3182f205d462a4d2f8e2a08c411c8bb904aa3162686c17d1a1934b62e38c3d0b9934ae383842508fd34a663084070892) (ReplayFast.packedGroup 6 0x1c2c20e84e71db93dfe38183d906ce39826b1c0f91ac61c2a7bec29304ed3dee1b0850707653de62228455192e1c127bbc135027e04aa6b1c41d1ac53dd6385842906e21b847174dd78dae375c3884f73981230141da4f718b1616243914f6f87b20d6c1db4f6d996e058c3884f6b8bf6180c6b44f698e1a0a0c0188e9e9ecf0d941ec83d69ecb3b047588c3b1bdd3d8e73b8c451b813d86311862518ad3bd63118ef49ebf19b47aec66f18b53bd62958ef49e833d043534f5b8e1a00ac7aa4f5982b63ae27abc223044231527aac70d02c20a2c74f4dd79bae0b3438a4f538a8a3b1a7a8c70d0c0207e43884cb7996e1c327a7caeb15fd3d365758afa98ff2b7c55d8c7e9e972a5c5544f4994de2a227a3ca6f1505328e5248a5e9dfb28745194e17943a28e270cce191c2d3c164bf899299df25fc4cc4ceb92a625a2678c95312dd335e66b89409e13241448f4c8199022462785c90512313c367838f0d15313c1e7838f0b15093c1e7838f0914e13c1e7198f0714c138ce6548e33149532a670a8ca91469385670a8cf119d633bc4f24e159c2a287a678cf0319e23c144d54f039e023c0c4ca4f019dfe3c044c04eff9c363bfc4b54e1b9c363bf44aa4e1b99ae386c4a14cd799be335c4974cdf9902337c48d4b8998be2e2467d8ca29903339c64089069e8b2e145c18c5d007234c40134f4398be018402480f7008d38160e085850b1a06f47024e37893203a471b4d5f889a189463084250812357a7a0c6190a713cfe35e84189e7b1af43524d558dee0ff2665c6f706f5384e37a8534999f0bc40794ce599ca333a705cce51122382c70988a899cf33946738ccb112536266c48d549e2336247884f0f9e1e3c4279dcb07162d3ce65828b169e6f2c1c58a4f35960a2c52799cae515ed3cc65728af49e5f2acc6414f2d951e2a92795ca9115453ca65478aa29e4f299c53e4f25947e2952791ca4114a93c865208a569e3f33645144ca7933e329a78ec9a1194d3c6e4bb898a9e3325d44c54f1792ee263266ec94912bd336e4a589609c3b387449c4ccf9122339a672cce5199e21a2672c86510f933de5ad8cf699db2d6c5af4f159e2a248a647cf151241387678a8e1d124933a667489089e2b3c546478ced19ca336c66e88d09e2b33a44864f1399d2242a67bcb5d19ed353e5a88d4e9aab2d046aa4f11967e3552726cb3d1c9936265908d889e1f2c7c6c44cc7963a331a6f1cb1b198d320e5608c8299932afc6644d71957a35c46f18ac89ae335c456a4f0d95023c2e5368f0994ba3c1e5238e33946232a670a8a1a99b327ac66c4ce193d23382671c9e719c5385e4f18cea9c2b33bc70a8e1713c232a44f84e179c2e27fa70ace151419329e4d88ca699eb26bc67a4cf3935a33ca70cc9a919e133be7828cef1c32269c71989b69c3338644e24f0593223c0e4be8f0192ce3bfe4a88efd927e386e4958cd7922e337e640890299cf229c7054c819c2632046738cdf1192229466b4c81990223d2709c88f1997219443c4ccd8ff23332708c7f7199933de67b8e1119962d9a708ce1116dd33de67b8e1319962d92709ce1116d936266c48b311c262ca26c4cd891671331e6638b2f1c262c9a663cd89166d320e6418de31599320e6b88ad8999333246f18aca999335c456b4c7f98fe378c5634c7f9ae22b4a66cccd918fe32a44fc4c7f9c2e281a66cce15142933866708cd9195227da66cce171409338670a8a1299c7338c6708ca913e9338670b8a0299c738545084ceb99d6338c65489f299c7385c5004ceb9c2a283a653cca719d638cc4df4ceb9c32273267accf519d638cc4de4ceb9c32272a679ccf319d638cc4dd4ceb9c322722678ccf119d638cc4dc4ceb9c32271a674cce919d6336c4668ce299d3320447c4e0b9c1633a46708cd91195382e64088f6999b33347058c7f1992320c6638e1a9df710543844ef98c2e1c0c10386150e1d36c62ec85d51b62343a77bc2d91ba13bd663185650a8e1492779c0c7192d37fe383848b1bfd3bc663082150156029a700c705091e38026dccc5f00b2013c0234d838e2e0b146c14df598ba37d26ddc6690cd636ec6dc4eef98c6056410981529b2f365c3834d6381f2358a776c6970d521a4a657ccaf0e093bae385824b049a043a774c3b50f0e0eea773c709099a1e242654d938e2e0ae43ae82b29aef35dc6c94d539aa61c3a772c4830e0d3b8e15b87169dc30abc38b4edf85721c5a76ec4df0e153b6e26d870a9db313243844ed7898e1c2276ac4dd0e153b4e26c870a9da331b42914ecf890a1c1a766c4870e0d3b2e23587049d93076c3884ec798c61492762c64b0e2931ce63986e69d8731ac2b14ec18aea1c3a63acc7505e53afe633838c9d7b16d43884ebb8b621c4265fcd35197d32f66448cbc9d73318c0a94eb78b661c4275acc65069531be637861c9d6715f43874eb18aee1c3a757c2310e293ab663080a69d5707643884ea983ba1c42753c1df0e213a960f087109d4731bc1064ea198d210fa74fc1850e193a7662e80269d37060c3864e998bee1c4a74bcc6b02e53a5611c87149d2708bc38a4e91846a1c52747c2330e293a3611b871498e331c41554e8b81ca1c12744c0e70e093a1e63084009d0b04443854e8382261c2a740c1150e1539fe0c6870c9cfb062c3864e7b830e1c3273cc64d0e29))) (q (ReplayFast.packedGroup 6 0x3ff67fe8710a12f1c1c245841d1d99327638484e7193942562cd859f18ad397e2cf836f1cbd424e0e1815702ea3fb2817c7150d8e40ba843c0cf170605f40149086a12300a474f508f80d601b45e18d069c632624718896312d9423609687430249422e7af86629acb3594381508980ce3a72843cc551b9a3a72842c32f2107110c840c31d19a537d62218df49b1b2c245858dfb1b1941fe4bc904112f541f638281371d1541ee3868e2d0ec639ea6e2c70d04fe371283cc0eb01da1c8277dcefb08261c12830c25f18b219f4830507783e61c825cfcbc3173e316283ad04b15e13a9e3b18ea6a0e70d7462d50719a6a171a837c6090b8d3db67b6870c9d8b3b1438a506d8cca1e7432f506b806e35da834c70505064192833cd9b1a6e38a42a6865a9d8b3b143cb8e6ea0cb00c472a4dc58e1a05dc6e250638d9239a2830cc6518b52f16386871502c22f1282fc5491d8d3a163858e810e7e3a126e8c6091ba14176056825704752e9e6558ba71cc93bee0578efb0e29416e5168a4f14323bf2810d02101f61c2a7eec7070a223f7282cc2791ef9415e493892901d203bc62c4dd387b2374a82ac70d02c209fc74f50539caa2edc74550518662324263fc09101261c825e3cbc718b13e5e382827f0e2a10443508e709fb31c14208869b1ce135b638b82c51ad939066348c5a9ff71c447fd8ebaa05b40b47208fd8a05b1c547208b031e7640b47cb4f2f9c823e5a80ed01d1e5d3846708901d18fd35c680e8d709e2733347894e199f4e386270acccd1f4e407c70a8a3899c73e9c6714f01999a407c780899899c33e9c6704f1f9f4e3c7a647cccd191d33a66668ce89e2b333478a4ca9999a3e9c80f8ca89dff333480f8efe9e0f407c7d38ccd1e0d38ce80f8ccd1f4e38cc52f4c81a03e33346404f03999a407c781504fa03e3334780899299af333480f8cd699bf333480f8cde99cf333480f8ce699cb333480f8ce49c37333480f8e1b12dd337670e8cdc99b7387466d4f0f9c823c3a6c4ce411b113c467208f10998f39046634de39c82378a799ce111e653cc67088f30999340746644c83a03a2ad4641504d9c222b82825ce1115c5412605b8eaca08f03340678c54a08b38c44a68956a0871a5434c87229bab1c0c5f683271ba940e63828e01063e123c81c504189f213d462d503f89d231ea81ec5690e1d40ee8138ea30e4140e63cb8ddaa06f290c7028a449ffb17fc7fe50358e1e0cc435b8ec0a0671c241af84f71bd140c645183e1114140be3108f5f1ced305e60b85cca05b36dc588502b8286017409550299ea23a62813c1b5036e1c82812ca2f0e1e294452990239c7e28dc50b8a209c5f3b4c3d08e2ea04312bc3844ca58a56370270ecccd1226323c70e4e1195b618c456e4ccd918a333446288c71c2232943844e11815e1c12666c7151df6231a80fd01f199a0c84708501f8e0a1c34708803519993e9e7d3870ca03b2ae47f58ab6a0370e741b58e5ea033031c80bc29904ed40567298900a0271c1c20e84991d99404609e8faf1cd1310e6218c390b9d403e62b8c79201b0e841958cd29fcf3f9c3314bf798ae102463c870918ae377470f4c0f981e2fdc62b500b873a0e8462b4d2998ae36742138d28a013310c61c85d0a00f311c61d85d0a00b1ad47604c998e0a315c64c84071805400e5fb8bf51cb540067308bfb1cb539ae38b86dd1cd53ffe1ee83df0e4532de3888cb71ffb0d846e14ffb8f0e36427b2c70f0e0e1ad41988c791ec93fe638183d906ca39827fbc54b0ccd3fd66d787149fe71aa462886649fe3056c7f64fef8e1e1ad41988ec0985f39a46178ed89fdb05a475c4feb9fd607e43864feb8c0a1c427f4c02b1d3930166048c050761353638183711a99350e6a187069fcf30fc32d4fe587ca0f8c3914fe3826e031c0944fe185ae0aea7efc48b18b5306e2e38fa30ba2306c62d4fdd891a3b927edc3710b8d3f665818f3b1f2e3f5e5888b131aae2be457e4fd58a4e3b1a705ce53122a3c2a64ec7091dae1e5476c4ce599ca32747054faf826e3ebc3844fd3949a3f465108a369f9f249c2528928996b141c65a4fcd9f3a376a7cccf990e1d3f2e383841f0cc630d47664fc98bb60d9c2e64e7595da2bf27dacfb50e0d3e6e7cd8e749f8f33b467b4fb38e0e324c2148fb29f8b249c25089289f87253c4ab4fb799323eda6daca931b6a2a5260acc1b182a3ada60ecc23183a3ada7e0c0f501ee31527dfc14102513ef649384991251358e1298d629f77174460d85c69f7304ec09a87209f6f100c7434e6b8f6a39aa7dac4290d62324c7d9cbfd1d993eb62728fac9f630cc43814faf88221c127d6c4eb0e453eae5458a9e9f532a7c5574def97da2fa45ff8dee9f4f27747b689de9f4b05ac75c4fa38e1e14fc2e88c471d653e860a18d48979b2f343904f9f8a7e3aca601ce71180639ca7cec6970d3a1c8a7c5cf8b0e1d3e6e3ca8dda9f33152c3578eb2993f327c62c4f979e1e378c6a78e4d19da35ac67b4d6384a21c8276ec0f90e163b743c68d629f2b13a462d4f9389d23afa7c8c1430e053e3e220844318ad3e364ab896c9f173e243d2870f06521ad467f4f898e1e0ca435a8eb09a7f1c0c1b885cd1a5a34fc7304f858e06184c7c24f879a1e316c29f85d09f0b1c0c1b883311cb53e0e1ab8e5e9f0304943a9812a9dbb) (q (ReplayFast.packedGroup 6 0x46260b08e7ea10b0e5c2b59084a30f1ac48788c251fcd3b1638a866d1d8930ee61d8c4920d946161628161042e3a52680cd010e29460e6468e530e0a415c85390baa30325e408b897aa2ff04644a6897b12ae40928bec143018e04dc02e82eb0261312e61e8c4b20d945c62b49170a2f7172c3d785c89d8f315c84a8ec69b2b365465f85ca9e7b1a8c79e84bea2f33234381888b2062337a673cce7191b21844318c8d00d21c0a8bbc95912da451a8bacc39188a41b28b9c3310c2615fa8b8c6110afd45be8268a3aa2db0b1410b8d6d0eb63b7a609cc131822172a75dc7711bc137ae3888deb0f5a3aea673cce719ca40c444650e9a04243a28b5c7a90d25354e358861f0d2538163878e051aa545a67f684fd1e2d459e33087a70cc53dd638585171ee945961dc83b7216200d47f68e54a2c73bec84d51619486379c522515f99e6260c4cb4e4194863904522515da1662bb28adc7150422388a768c49b1da13e9e2ff8fa69e67385c7994f0d8852199a886d0b7033e3b02721ce432219407e0558eae97533b245d48ea49f4f0d842dc4ccd816e3bc26b8d11b1ae233347d3901f1e1a2ab2679d11b19e5386688d8e1899eb446c67a4f1da2363c72653d11b194d32a688d8ca89c67446c71951598e2a0b141088e949b5f36bc386515788a21454772515595f23364580902d1e762bb47978ae91b6e2c42872c70906c243928a9c5690e25454668b8cb2974b0b0c63a4ba197422e947074e07947a381a86bc62921ad3f0e4c38e311c7a3f0a867c7070652433a8a7d0410e114466370836f2231453649384a71251452e29f85d71b1d4526521858d1489451e4c2894d19d542ae60190ab1ce53e167c285170e0545162b59143865e3b028a0c65b0f62197289fc24115f144f689a9132a0c32c24585867f20c144ee7578efb9df61c2289cc70906b212dc73451378652123c7724f699ea23da2839d0730e2144d624684911a312ed67ef841119413a0e38581431d062ed470751339a1e44141b48d20a2631c54668827f17732ee474a5073a0e63442897c32b1925441e38885d7220d44b67af85430cc944ae381870b009a050c6c28bab97563a0a894c04d1c9d449e1458714a24b12cc25b8c56a247102c273848b1d4141de0fe9076a243109c743511f884e3a1a7c8cf911f0136be6d782910e2a1a6c382511d87d60fc46c0511b934a3fb44d14f159e2a244c48e5061961241845854dc18e121b1c7344e679cce1ec46e04e299c520a643314db38f5236ca88cc5c70f561722872c7090d92141c25990e4a22f321c8628eaca22b24c4729911392023c2449989131e15361e6c38128a2231c4465c8eb6a21f391c886cc2f18b5442e3838c791b5935462ef8d509b4f1c14245840d1ce542de85b8da70e05442621486b10cb5338e6718cd2a20f14b47fd51059a1e316c2a185d0a20730841d84c938e0e145c6495101961a331a6a6c7030c263532799ca4d1c7e416a671c0350e193c5e0938747025931ce3668c729e373c6c78b897912f625c44b2875f12c5412e07c902a9b2f1c1c35b8d96a193432438a501da03a412a641cc8320953cc66418f3099e733cc6714c8f991e24d278acf15126d412e8258f3299b3412c5794ce199c23e9c66c8a2aa1ff3384513504d99c228926b8cd71209933265588cc8a1fb1ac438350fb80d20e4c38150f985421c3c35d8706a1ef01a41d187029fdb142c38450679a72419a86ecddd21b92e2e5c58fec9ec314f47b050a597ca429276ed0211db943465f290d09f2f0a0c7cb4faf826e04f47d78e729bab2fac6ea4b89826e04f47d78e709fe3084c7f84f7988a23de2681cd030e292e0e5c18b88a1872f9c86150938442424a6fac32b1be939062c28de70b1a3902830c26120c13bd62ca8ef499873db46614cc59eda3312784cf131e11397e2558e5ea1eb35a46dd8505076d43ce66a81431c5f38bc38550f18ae215bc62b50efa18a1bbc38b4bf797ee1c22876c289050a1c82735c1011cd61c22875cbcf0e4143a638b82eb1cc5439e6e58eb8a1cb101c7344db38e263a646d9839b0251438e5578cc8a1c30cc46d650df8c6218ac73150dd98ae31e421184a921ad3fb67ab8fec9cd739ac38b4f599eb23152735c5930d9212b473550db86423a7a86cc705063a3f6286bc4091d0d435633685430cbd434e7f38c5aa1a32f842c8854921493d96383870f1fde15147b250cf891e3b3a866c5431f6a316a865ce1f1df63aba864ce8f1d2a3bec6d78e709fc303e47f050c7a186315a862c21b043a315284dc709213639a284ed09d0e29397e1ac8e5ea1872f8c5ef84a91a514306032806718a942fe80e8f30a17b07c439050bb9226335a85cc283204e41ea854d0a91c721c4285bc3330e0d393e3818e4f0e7635fa85aca9b216741345558d70a1630edc3bf83b89fbf123c7ef50af8e1a15cc2b48e7f204e1c3a856c5a90b563702855cc3518b542a654981ef1529429e45188a1012e40c43814fa995163ea46644f619ec214a476350a59bba14ac7634e1194861dac5224f4b9e963842758c3311d613e7e38786091f3d428e38186111cb53b5676a879b1db5375e6eb87089f0712ac1b78f8299671abc65950a1872a0d5c2558e5ea13f030c0628c54a13b104434d8dc0a1371e846f450998e16258c71e902592da260a703ce072049) (ReplayFast.packedGroup 6 0x3fc8608fc70e05419e33b8fac9faf03e4385826904da1c1c2148fd71d7206540d581a9034e1b8434590669faf1c4c07f90c11f8e1c0a5edc7130b1e18246d94bd9a22a1c3438b91b304d2098c136826f04d62f6464b8f81024e33545ed8bbb0e123fb409c83611fae44fc6158c2f0e2617fc87580351a820ec43818fa10e0e1c2c8e0826321fa2f3c5e681810e4242bc0df8f8aa38339fc8e0870721fa163c6888bfb180e10a47224f8b9f163e7c6654bd98e2643ec88a91b304d2098c137826b0bfe2f646b581331e2e3f1c3814bd98e2e2f6c5ec908d025a3aec77187091fda37646eb82c506c20edc1d98c7b19fa35147344d6b84d2098c136826b1ad63bec3848361195246cc137826b1e2e3f1c3814d6b8bfe43ec386826904c609b4135913f1ad63fb409c81370e120d841d9918f21d535ae13591b304de3c5c7e387029c9b39346b54fc78f522f2a88ad1b304d2098c136826f04d6408488a870906c23f5c3898709204246cc137826b1f8e04cc78b812d0e0604fc38584a9095643c45e54fc7a1f617fc88a870906c202b40558efb20421c5c134826304da09ac7e38fed01b604e409b811b076e0ecc74f8e2d180247045e48bcf03fe08046ae8bd30e420a5c5ec8cbd1d7634146ec909b1bd233f48208e809f8f46cc137902104d63c5c38185ff0b1e1ea48aa4fd79df63e040938bdb177632a67f680db02722f4c875ce9f1c5a2f248754bcb8bfe163c8aa4bd38e121c5c15e90a51dc61c2c5e9909b0da63a5288ac26304d21c2461591150e2544fe38b82bd04762f4c7714bcd8536409a852c717057a0b447715165857a0b043904c2b9bae1b4c75751158b1e17fc71c894d19ba09ac131826923661c241b0902114321c3459d8717131e09b413790fd0f521a3c3458aa7222a163c2ff90210e1a43ec74c860d0c121c0c387916900ba405c1d983b71802463c74f91c1222233f483985bd1855445664b8f81024e21dc66a8bdb17763fb409c8ce71e263c548e5895b1e36329c78f91550e0622347d0870712261c2c4b1891d1c7a426c25484ab12e244544c391c91336255c67a9099209a265c6798a21147a381c79091c71e4e45941cb85f318ae42947168e7f01b203848e09111124e24045348ffd0bb629dc3228f2b15d23a445e690bf227e2f2c4508ca91c66446c52791cd14e62a347a48a9f1536438c859907515da2c047eb8afd1e763c446a78fc71ad639346638b0d1f6636028b2c58f0bfe1c348b283b31802463c22e8e9f1d1247048098cfd20e54296134826321fa42941348263036a43445e650a58e1e15148528eb3037e2f328aac3912307183474c4cc19982460a8cdd19b22a932366608c8d2175304e6098cc1191a35c2816d19b20593cbe8cd8f2e9947304c651511b9982323488d8e149e0332346608f009e4f304c7934d73982635ca654cc8d198232a277fcc8d19823bfa783cc131982323488d8f06990332346404f03991a3304781504f991a33048274cd7991a330466b4cdf991a337a672cc8d19c936666608d989c3733046468e1a99bb330466e4e1d998238744a489609a9f466c6a74d6ba33635aa8e6cc1314c5472e6608946a39333044a251c7982629928e2cd9d084e196a8e1c70f0c260cb47604c7b98f63b628e0c1cd1ad946fe6028d0f18b6310475e51bd9d2a08f476f51bb84d2098c136826f04d643f480b87070852187c8b351b98e2e3b7c3ad8e62a36f107c61b9166a36b107c33791669f2b139c7ca51b38de21c4a8d8c02b1e8946be77d82ad1d5d309e7f58e9e986302ac756513b8dc2442276cced91dce375c89d4c2b985637a46188c2722cd46b677d8e68a357184c7f74bd5816a3ab2615cc2b186e1982702ce050c121c4a5e6ce91179a3abc5ea8e909c6733046098c8d1952328c79e8e32a35331b439051a7930a253c67550658e1a36bc34d90650e0933be6778cf2a3431c1401891a0a34b3db474f91a38ed23a6a8d0c70501560a2c72a519f8e1a0a2c74d4f3d945a3844517519b96961b8c5a64c1394b21c4c2d08a5a99b733044a38cda9c6325cc718518789da04643854d459802351279fc4550e0d332e7348d451db13656388858f0bfe3ada660c93b204224f2822c70b12ca25c48225197a32e1c4a75dc7171d763b828cecafd15364572612c47108ee3f9a8cbcc4b232e30948ce4d01a0ea2c026f5c5650ad6315a612cc250d623f9a8ced19d22ea1bbc38b870d189637ac3588fe7085246748ba86ef0e2e1c348108bf117da340413f82171982408437786b11fce10a46258d95199612f437884b899831c442a1906d1ebe19f48c54deb9bd646142a1906ca30b2fc45f68f5f0cfa1c5413f91849d8b463c74f4d0197e634047628efb0982330425d8f3f097d36565f885430b1e36528cecc4b233a465c8c3509183ee42428cec6b11fce10a461291750dde312c8108bf1233a1bc4609854317ba45ec25c84bd199637d465f519da2ea312c37786b11fce30948ce870d233610a48108bf117da1bc43748c130a862f7483684b91ebe19cc79e519d8d621a4c2298c138a86304c763519b8d6236bc34984450e0a0a2c8ccc7150cda39ba668c71502c233428cbc543182546562ff85b8a3273bf48c8cf051c3137163868c59005a37128c5c71502c2462a8c7c321006a1c128c6c14321823e028c5c2c51d29)))) (q (q (ReplayFast.packedGroup 6 0x343c88890da9f07107c33f91669ce744543828e730a0e1c22739c58f222a1c147398f8320421c241b0826304d231ec71d84e90e0a09a4131826d04de09ac87e8707088a3b7c38284450c12452c62d86871bb53b7e387901708521b84343868b1bb63b7a7c1d1150e0a3e0c137850304d63fb478b8fc70e053e0e2c791150e0a39cc384836118661c5438384450bfe1c5c7c18dd7058a426c67e8eb7081641cc2ea85d91f6a44d46ed4f839ce61b8488a87050e120d846198707088a09a41318eaf1df6426c70086d10d9e1a1c6508caf227944d628685191f3930ce38486d31a2f104484d4e738e2e09bc135870b236603e47398fed1e2e3f1c3814e738e2e46cc13582690e16163c7398d170e121c1c1b091150e0a1a3c2ff826304da09bc74c8bcb0dd21a1c3818ddb195e3e84687805d1ef61c3486d8c33222230ac3678efb226a328268bc26b04d21c2c38b80f91ce6163c2ff91150e0a098c13686910d1215a4387870d0e0e1c241b085071bb630cc38386890d2232bc688826f04d609a41368263202e1c343488dd71a0a30ac74a91311a2e3e0a619c7170e0a388c5e78efb21b634f27c1cefb1f05376e382848f063e376a739c26b04d21c2c2c785ff222a1c14131826d0d361a3c38483610da6141c2088fd91bd2300c73990db186630745e7c1cd03aa46e27c1c7070e1a1c14131826d0d1a1a247388e730642122c7168d0f037633e46338c5b22ea150c761c67d1d85445638986ef0e26163c88a87150e263e0c1ca83971bba2f3c3878569221e1c2489090dd0e0d470638490dd0e0d3e0e3898bcf0e1e15a42ff913e979f443c38491150e2a1c4c3838bcf072a0e5c86e856f21a12f3e88a8715221e1c245e7871704de09ac134826d04c6405c30f8707085246cc38985ff1f8e1b847c1870322123e842a490dd0ae23a6437485c5238214347174e0587320e447d08702a21f09bc135870b179e1c5c3898fc70e061bc47d04bcf8e26163c87d87130bfe2f3c3878569227d3ba638483611dd20ecc600910e979f2f3c87d87130bfe445438a826904c609b4137826b21fa405c38384290c3e3814721874700ba1c247238fed0a0a14248e08db29c871c4c7e387029c8f1c2436983610bfe391c77483b31802390c7af852d0cc230f47d34e05a22a1c54137826b04da098c5e790fb0e264084702805d22d21c241b08ee90dd21bb46dd91ba9c0b1c4c7e38702a38346ec303860b1ad12f3e389858f21f61c4c2ff8bcf23821c2c87d87170e2617fc88a871504d2098c136826f04d643f480b829b0e0e187c8d980f900ba3c5c7df8fed02721c241b086d31dd20ecc6008e0521d52f3e3878569227d43ae386803521d53816385871705a23b84771876d1c092f6e4898bdb0e0d47063898fc70e0535063088e989f1330041db4c8b8da6322a7e9ca2f0e1e1c3450c8e3f1fa537be3838def1f11435e227842321ad30be2a5913a9db737e46374bdb99022f6a833cd0f06ba3722714d0dd065e442a7a9c52b0c4e3d4a890c52b1ea5397e8c38c5897b7366480a8c8c97932bb45e451998e2a14b48cc4e05a36a387e883907299ff14ac6e14c3f987e33fa6b1c4990942316a774cee90e192f2657e91009cbb374c6ea83270f16397282ec9791305432e3708cb2a22b44543778712984f319c62d4ee99dd2463c61383b697ef14242828722983b33f460e8c5a9f7f04cc09f812c9bb31c4c137826b21fa3f1c7eb86e10e0636747d0870708524424717854906d231e47e590cc97f72fec1d851438cee19ec39151c5a38a315a76fcfe71f293f5e1ca8f8299ff1c3c67f87831d652f666eb8d05047a3a5288ac717222a2f647eb8edf22861c5c5ec8edf1fae1c4c14c870f0ad21c1c14b82ad1bb217fc8d9870901fe1c34134826304da09bc1358fc7227e1c0c1ca83970d1e1a2c7df802b190e33ec6318bf72196315a7dfcfbf072e0e543878569055a41746ec87090e1a3a7c71681cd17922fdc74a8eaf1ac63bec09c8e1f0252315c66a85451dba38128a1c71301f21c2c87e8707228603e43858707055a376438980ff04d2098c136826f17b6321c67d8c631cbe0e541cb8bf70d1631e462b8eaf1df6448272fc0f90e1610a437087130bfe1c2413482631cbe1a2c63c8e292212419c74a8eaf0cee3bec70f90f11d321ba437686070b8a3eb476d50678da618fc7fe4bf7872e0e5438486d317ee3a762958ffc9dbf3f5c38b8bd91dbe3a728dec67d18b544362c28c5aa27f1c4c2c786091d313a7638980f90e1643f4383914301f21c2c370826904c609b41378bdb190e3e943459108a2871c3c304854b22853b7e38982990e1e15a4383826b04d23b7c14b85ff1fae1c5c8d98bd901f21c2c384870d04c609b413790fd1796163c30487031d323efc1ca83970d1e1a2c74e80f90e161c246318eb918ae437411f913e9d3b321c0158e9d1c5a43ac88682c10a8a43748de513f9c3e3bec7484fbf82663efa8a1c70f22321b84884868d2286367276fc717057a0b3c76f4bdb8e1a00ac74e819b1c593f5e135826f17b2048408e87130bfe3f5c5ed870e9faf1c4c2ff826d17b2047409087170e120d8407c870b222a09a4131826f04d643f480b870708523f5c6ec82ad1b6644fc0e186e10c0e182c3459167221216f42e28d951b923b6c36890671d2944fe5ec87130e2e) (q (ReplayFast.packedGroup 6 0x244c785870d0e2e1c1c71c870521f6019c0328713154e3f1c2ff888d240235c430489590e1e28bc7188e3f13363c9467a904d147629448e38f271e52485c64484290e1625948bb899719e63f4c8e68a7915162a7c8718c8305da1c2471c8aa716322cec8cd90b315362a1c5398a690e261c5c57c921516163cd47978b11160241d457390ef058a46e467d81c30186445a90bce391432263c4808ce91e2a336c8e5887719ce444c8e4895d1e36329c78f871321f617fc9008609145e1c343878e3f1e4a1c1c4898f0b1f8e22346b889591c62266c67a904d147629448e38f271e52182c3038aa700ca019c59d87170e0a2c648b392170dc21c2c4b29177132e33cc7e991cd14f22a2c54f90e319060bb43749212a42f459c71c8a19131e24046748f1519b6472c43b8ce7222647244ae8f1b194e3c7c38990fb0bfe48043048a2f0e1a1c3c71f8f250e0e244c7858fc7111a35c44ac8e31133633d48268a3b14a2471c7938f290c16181c553806500ce2cec38b87051632196c2a485bd05da1ba490b92190e261c5c176806500ce1c1c38491670e1a1c5c3828fd718f245ac6d7920f06c21b4c31b9194a41f1c549078c4ea43325948bb899719e63f4c8e68a7915162a7c8718c832425485e50c890119d23c5466d91cb10ee339c88991c912ba3c6c6538f1f145e1c343878e3f1e4a3c2c6b889591c62266c67a904d147629448e38f271e522cec8d3899719e63f4c8e68a7915162a7c8718c83233642cc54d8a8714ea443470c870912c61c2c71e8f05129a33aa90ace39154e2c6459d919b21662a6c5438a7314d21c4c2ff92010c16181c38686e92421484e8cd90b315362a1c5398a690e1248462ff871706c243d438a828b241f43bc1628e23237248360558cfaa4173f1c38152098e2618348059200a40f1c3c2b491aaa40b15bc8684f419ea232f474f8d5d2355311638a860d1aca1b4c30f91b522d6466479f812d19aa396c800847d18b6459c1f18d68a40348043894c4fa2ce313c382870d0e2a0a2c2ff83611b2a3af43688c451e821a8a884c6e10a9218b488452038e2643c462b83971d3148063d48e98a3ff0db46b251ab8e1e152c8d551fd8e161b841b88517085238ba7e3cfc70e2547ee88991c8a3f3293c8e651a18e0a04dc06191a0a3ef47ac4c14fef8e1e18447f7517f9b3231ac8bf9056a3eb228c04c88a0a3e715c42b790dca3e31c5474a874f1d1d45768ae902ca363019c8d84dc39bae0b146e151ef9142425e04d9096a3db335476651eb9c7a25928ecd1d91c31380e5848b0b1b02098412f8e02a3d3019403390c1222f02ac88b4c3f8a8230fc33251e79912198a72fc97912f6045c72f51e58cda150433251d592ca260c8a391d520fd478e70c8f0523c325e44bd907f0232045c71a51df92f225ec08c811719f1477666c8b00a3b7463c1d951d999463c12660c61f1a8a45aa749c395072e4702748ce910ee23a4a6b8c877120235c46cc8c6b1981475e5888f2ea21b2864386870f145e38fc61c5149948629148a4910ca3ab3f146cc4f3394323ccc3864cc598c6326a622cc4519893e267c483b2a0b7373464b4e11a39a384482d51d3946e3a2261fcc49187d47466348c58a39f266c67a4e159262472265eccbd1d3d35c643b89011b3232347de8e08a177030c66650139c6e24a280dc35920353a2652691cc9d0300c483e4cbd83223a6a656ccad1ebd2f4e0ce81a31c4d35762b98712a03712ac80d4e9783663a5a8a5d14b161535ae8718a9b1ad532a6210866f081e139c7504e699b3225626a2c6430c82370a6b5d0b32335328e6cc8ceaa327464c6514ccb944628da6f8c70718f237c27cfca87180f29348e68a729f173ecc86950af9ebe1982875c9271252415c6338d62a34f25644b1909912da469a8ddc99719e530f662c8cf91d2d38866cc895912d9324e85b8c930e05425e04e87209bdf1c3473f87391cf93c0e7818e18a1a73f2c869514b84be098462c4d29961219c45855137a26e1c1a76cc40b1dcd2f660148f44a22330e47a34d478da21b3c3915135864e0f0c1e391349b6738fc50b4c399dfa328a622cc4518721982866c6e10e0e43348845115895212ac62b4dd997d2343c1b38d7ca387373c8e14e0d8e121b4c7064e739ce637641cc8712a30f25e48c3897a9bb3376438382990e1e1c241b08e7321f609ac88a870504de36cc38b8d4704d2098c13690fd0e2617fc702858f0ad21824385911117b2408476c8d2922963e525ecc7150e0e111438490fd024a2f6466a909b1bde425c77d8e211a2134a638384450e1e433c3cd8dee977704945dd81269dcb1e6c77251ad990e04926ecc7071bb2163c3894dd984d609b41318269222a36cc73987050e2e351c88884450e120d8487e8dd9204203e476c91ad0e161b84214910f1f2a376c34191090a921c4c1ca83971a51376673990fb04d609bc6d987170e12049466a8713072e38146ec870aa21f150c88751118e0a1114384836118661b4c7ec870b2222436e5e790da9b671bbc3894fcd8e0a35647e64c25984a3f7a7eac53d1fa93a1e2118e869c8f1c14222869b1b4d39ce73986ef0e25390e658870718b60c9c61451ad9d2a3a446eb91aca21f19f432e51359a1e3482739ce730e253b7e27887229c771c14245840b1d954446382844506c21a6c6d390391fb2) (ReplayFast.packedGroup 6 0x338278fcca71e3d353e6a78ceca38f471c7934d71a38e29e28e5d1c714ed323e64791ca9e2b3c548e54cf5933a33d28e4c933239148369068714a37f46fc38850c9a3e2432279dcf3b0e2d30fe61f870ea01f43c480751218b2244828aad1550e25381687b8e04a1234244386517d81f245f28b6d16d0e2d454616b9150a2af455c3835145a28a1c3a5c5cb871715406e2cb901aa1af12a486b4bcb97961c4a5ecc05b17b145a6810916899773bec65d511397c62f7c6ce4cdb86c21bbc59d87a90dd21bb44808ce91e2a336c8e5887719ce444c8e4895d1e36263c6538a191e3e1c3471f89131e161c1c3828db10bfe38e458c8aa71f8e1c0c4468d7112b238c44cd8cf5209a3c8c70380f9222e346c6828ee300d2074467e8eb7240244fc5348cc10bba17042de8a2f1ae629fc51d8f2914a242fc8e38a7715162a7c8719075205a2bb48598a9b150e29cc8e68fd319e6265c8bb88a31142429c704809918d230f2703c70d1f8e1c0c8d883610f521ba43768a190e0e36c42ff898f0e16258c84c899719e6288470391c71e4e3c148108e6b01fe321c6988c6321262e2c15691f11d261b4c9088d531b921a546d78e250a0a3ba2782ca19144238f455383610dde17fc71c8ee31dc207445348a771e56330485f86ef1676263c58c894d19d63c1470c8a7f1e662a2c8e68a9f14e6438c543907515364572660cae719822ba27ebc705241636c4176870d0e0e3cfc22784530f521bbc3848fc70e0646c414f8247048236c42ff824b049a0d847eb870b01f23efc0a191171a0a3c5c68d8ee31d0a2e8c77580691fda04e40e88bd7010201fc89f83b3076e33f48138c011a72453c6988de91df641227ebc3611b623f5c62b8c6321a2321c38a8d051e2e0a2c7f69163a2c63a426d8c6ef0e2d46c606291b0a1df43bc70c517792261c1c646895922ee47dc4b28e1b0dc2249c4948fbd0b9639246d851358e0e44d46955219a18a3cea748ce910e2941ae381808f20d5469e1938c909f971b847e55143a2862c2a637cdbb18de35a2893c1671d71482e90586f10e25322e6458708a197109c8654dada2ce19943718df2a09f413c70c514ba2962c22909c677161546ae4c18ceea3ef47dc8bb51d794fe2a1a72ec70317da3972908c6d3220d3c067808cf2974f2e9c67c4f2f8c1a480279dc2c519f646e28cdcf5f0cc948568628e629cc318247cc51c38e1e152c8e14ff98e060dc43708ff91cc240047af91670cca10842a18dd29ad70e541cb8c56a19b1c3c67c8c5902ce34da7e5cfcb2199482e90586ef0e253d0679f911998f2348c1b790f29dbf25e44bd8de51dbd483638b82c52372483475752178bb63af2905c7130e1a1c149058031026e485c30f8715051618b431787170e0e263c55391191e820bb438b4f41a0961c0c7a092089b33366467851198e1a1c140188a19120233a478a8cdb23961c5c4a6895b1e36329c78f861f0e2a0a2c3848ae9167629fc71c90fd16321c2c4b191fd1c7a25c4446898719ca266c8898cf5239241344ab9099132e33cc5108e07147a471c7908f271e5242fc88c8bd3197a3f4c0fb82ed239a29a453c8a7315162a1c54f8d6aa2331c3c2a58609228a44646ce520399d643ac6cc520b9432263c4808ce91e2a472c38287170e1a485c4a6895b10ee339c88991c912ae38c44cd8cf5209a244c78585ff19b63c6c6538f1f0c3e1c24574862d0c5e2cec53f870715f238e458c8aa71f8e1c0c4468d7119e2482c901911721f6019c03292010c121c3c5178e3f14763c9452891c71e4e3ca485f92150bfe4804304860b0c0e2a9c30f8ae90e1a2cec57c8e39163238f44c189970dd233cc7e991cd14f22a2c54f90e3233641d48598b0115363cec5438f2f14e62c445349211161548564b29177132e33cc7e991cd14f22a2c54f90e320ea48545808b0b1e76475a901caa714322c643858963213238f47eb8ceb132e3c149018cf31c3218245108fd3221a381c51e91cd14ea471c7908a79151a2a1c7938f2b153e2a6c66490b3217e466a905c2ed0e2d485e38b8707242e10a43858705241604dc8d582ed209546ae7e38702a42f1c4c384921724161c5c8d58705026e412c38590cb0e1e1c1c88486e123fa0174386803121fa3f5c63c916b242636bc7c08cbd01fe04040378d311c5a06640cd8caaa357485c87e916724161c5c38387050e0647f407c87a90dda1ba48d590f71ef236b47c04c45a13e326a6d6ccd51b5a3b3461a9134a3571c0c8d5860d0e1a1c140189029188a32f48689126988b1c0c8d5860d0e1a1c14018813721fa480481485f9197a36bc145916b188a0db463c521785da1c5a6eccbef1bb1482e38b8a7f0e0e1c1487e920b242e469c214870b05da445a8d3d0fd14fe482c90b87170e0a469c1768716a34f445c38586e10e1228644c7890119d23c5466d91cb10ee339c88991c912ba3c6c6538f1f196628bc386870f1c7e3c943828717222e1c2c4b189711f86266c67a904d147629448e38f2712263c2c59d8a7f0e0e38e458c91fd1c7a22346b891a7132e33cc7e991cd14f23cac5458a9f129a33ac7828e19221a29d45438a9b1992320c8cd8aa72165484e32d8cd521e63ed47e583690b8a441288bc14301f23e02877c94d209d485e50c898f120233a478a8cdb239621dc67391132392257478d8ca71e3e))) (q (q (ReplayFast.packedGroup 6 0x48fe3868ec10afe334c0dd923e9e3310a438350b3a1663c6454e500386e2400a890c567224144d638b91351bc13a9e712922f1d4d491e2228c4ea48b44748a15243877637068c7870c97671c0c1c8860d1ac92e366118f5e9d8b1c340bb8ec49c373fb42808126991f323c4938f1519d2240447f875712512e8e5d187049f6f0e5c85b85710632334c2298706a3d747ac38450aba1561c12780ccd71e012f8e5f18fb699af335c70d522999ae48a28e1cbdd238548d691a8714a45b48b438251f7a3ee1c4a79fc0c71e7d43a625690e89a7f05dc69f5217a42e1c42839cbf120e535be38b8d6f1dc13b5676a870a9b7307146dc4eef82ea3bba64fcc9f1525382e70591fa9f7f03e47df4eb19d621c3a5c8cb91171a415a5cdcb971726415a5e0cbc117362eca5cec27f1739305e6108c16a24b1c2420891250a0e37027edc6e11fb549066348da0a3331a6c8cc4c9f952a42a464f512d97e22fb4358912c9bbf1c0c195839f1bbd48fe8c78e7aa47b1c142838fd89f6f106c7db523b82863f0409251c38e1e1abc8e15239850641ea91bc69b0e0a00c43864e818e0a0a0c74050e7a1ce31526dcc0491b7148d620886c71ced4626386827f23113bbe0b48eee9feb1a847fa52339bae1b1c8dc523185da1bbc7314d8b8c5e1ac46c5522f8bc2179c3914c4f8c3e313a916c5071c7545ce35b9172a45738e453551418d6e4502697c71518b2057c69752299c3646ea6c7c6091b1d41c68388d7ea44f055c7d252258e2a058489852238c1a3492831d0630e11488687590eea43f1c54140901fa03e1c5290ed0fd0532196c21287069dd73bac38b521b9fda04dc1d94f3f9e7e1c1c627c6b122d546566e68f810202336a754c4a91d0d3a9e3888ea71d513f0e4ab904512e63f0a66dc13719b5483e64484291c1d32f635b8cbc9a2f1c242838d16a0930d842ff83b69a731c3c30485690a963b02600c7130e2217fc2c78d950b7a48028fbc3911e5d386e6738f13123a38544ac8e1b23ee1c228f5ceff23d5413e4b2904ea287450c5845057a0ae1c14729870697af0a0c80c4eeb85ae34ca701d14d1c052ee65dc8eae9747300c8cc4ded8e2a1a6c30f8dec9d0b35cc7944fff8db23ffa69fc27b036e389a800d0011a7d45761b385c89bdb1c54206866f1bd933de3118cf69e6730648bd4e1f8bfe387a855c7150e1230cc20886d306be37b47b190aa9ac314ac84e51998e2a3d7c73b91991ac13e7e8598f9f1535386669a8b829dd3024c751521186e2343c2a186e10ba539ae1b685c6995b19a43358cac9e0b075c0e78e62987b255c812d0252375382e7848e151c164722894c703011a44a2909d213161133064a6895719821c22889d11322a145de4c18cf4a413339c9044cf3a0423e027e9ca51238d47368c88e3d0e11346e7ca835f1dad48267848e149d033a04382512fa25e1c1a851c7130b1e428a87cc10100ca3e0284cc9572131474e3878a2f1c7e474a7ebcd0f093e38927a9c25922b1428e8518e732415428e8d990a30e2e3d4c38a87051fae0a2c3864fd7a1461c5c73987071ea63f5c389870b0e2e1c54108870921420d8437686e90f5217fc87c870f0c1244fc1cb86e1085209047cc8d9d1fee45647488e9518a23bec6eb909b24123ada851c6ef0e253ec67d890a29c0f1c1c63284a101e13c9e38985ff1c0a44fa6a0c5ff1a8133b687b805d1f0933866eb86c9237147be8f788a2a06b1c3c2a58613206947ae67791eb1e01421e1988dc69cbb2fac72e4cc9953633225c2d0ff14753d0654e8cc89ea739cc7a94db981fa36e290bc35d242d3ece38384291f663b347a28c5a9797228c6d288a09a830e446a04cc199e247da67bc52b20bd3f9e2148fe69a9f353c67b4cbd885232f2816c41f0cb940762a19140a0bb1c0c8da860d22ce39747bf8f5e9ff31c0c3068ff8a3ab475482e4f45892a125c39151358ee6398a6f8d1b12126321a904c5051c4944863139120a1a33394785502994a2472a78cca7f1e8d32e63698e1e9b633f1c4464f538e261bc43d482ed0e0a3f1c2ff87031ea61c4c3788db09ea71c3c7a9913f21ee445c749870a9a9b1c0c19885171a9932f6370854b2281451e2a69140a2ff2a3454f51d592ca1c2c8ea917f228d41ce5f78be920e5404e8098926a33b46745864cdba13e348a6a9c9271ac624a2750c40f1d4136c66d887129faf1c4c6d8d20b0e0e43f438687051b623f5c37786e90f520bb43768d5319b62f4c0188a2f197a07dc65c8f190e1a1c1c6a98031197a07cc65c8137048e36c41258295053e43f407c904b1dc61c0c3069029073a43dc1d08f771f0236748b28cd522d61c5434a90d1241237c4212913507863b3424a8f449e331c245348aa70e1a1c1c59d890119d2244c48e8e39163238fc50c898f1e2a3874385896323fa38f478c888d1e3e33947928f0b1ae647244ae89711f86473c8268a3b14a2472c795894d14fe255c5459099153e46ec8718a21203a28dc7448a73150e2a6c8598cd9205a2bb41b08cc099b73f5c6d8870905da482c1258241048e1d9c87e8cda9e8b38946be4d53851636bc6a987149faf1c146d887070e1a3f5c09b87a905da3d148258bcb0e053d1617687090e1610a43708031026e11548fe870300ba3d146628f409ec32f845f28f60970f2e1c5c290869e3b3c746704ca7994e) (ReplayFast.packedGroup 6 0x167c2e952cd8b3e41ba707cd3506da0dbc381870b028603e470752cb8e120d843698d16a59335740bb870f0c122ffa963c6b70a9615fa747ce8d0eca3a3a5e3d18b17722f1a812ca190e1a40a48e59037146e2e6c8c08a211cd24092802c5692009339667291c912264342953d04f123a4724954890121a1482638288ff1ca6482266eccdd254d4aee67892a31e364a3495d4f2199e24a8c78d90452575472e52991ca9ae3294c6b851c794a6471a87fd0ff1e414b1687f8a3ca09b413479052c3a09a28f267ac98519e946ee4c291ba991f323c4ad51eb991e257270ecc8f1c393c5678a895aa5473c544ae4cf19e2a3872646cc8d19e133ae6468cea9e1332344ac4ce799ce3c22789cce71e2533966728f08a57b2fbc95e5291a522315a7e0d09f1f813e3e88a8f8e97cf2f9c951525b9bd6496a66bccd723d53d9e1c88f669d673acc38952b5a56a1c1a960c6e90e254a3e9478712a007166c8014c31843a30c26c7cbf31b1d499636d92649aeb09fc6ba4be397ce2f8a699cd330e2d2e960fa8ba49cd7183473551c397be470a69fcd3f0e1933de2c88cf6a29f2fac8a752bf9a6a41ba95ecfdf081611b25fdc6ef0e254a9e78d92a6a55704dc9554ccd999a263c5fd895d194e473c4a68fc2a577473c65352a7a54e329a827cce51e254a3638589631c7a4a32743c08d009601d28a6d1871722453474350d382be389a5fecd3507c22eca5fdce1d12ba3c6a930d2610de21c4a930d261131e3c7c70e8f1b129a256a8e6c4250e0d3bfe77f91cca19f1c1c35b90ce97f32fe45fd4d2b8e0e34ac2128ecd17fa434a5d7cbaf1d5d306e5ff8c1aa0e31c1c35b91371962316a655ccab1df241c28e6d1cd209d42463868161212138d685391f51c6a38226c2cc191ebd3846381805d028644a2765cfdf1d9531665dc8c589d83411c846506b8e0601748354e719c9600c473852958e2a1b4c94a52ada55a1c5a5ffcbff1d8130ce384835f1865474e8e98e111d11341e381805d1a0e361277ed0f7073204927c7cc57080e3e3a8fcce8923f23cf477e4c77840a0a7c63b52b98e06183464a4eb38c0e3aca95bc6c7226933364898c8ea4930c6492451ffa3fe1c0a7e0cfc1199a315295ad1370f36433a959cfed09fe04aa958c6e30db635ba957c2ef1a9d390645188a1214e0fbc720514f97e6453a728c1430532081416d8e5099431c1434d8ca0a55b087c93e4db3945e1c3c7908f251b664132806c4530ae240327b3c5171ecd4aae0638d869fdf321c1758ef29ecf0cc43088f66a07b40f47f752a98e0e244c7298e14a54f3f0c8e74d339bc21dd469952a59a6a352a5edcbdb19d53c8e2a48ec6a483490464f51458e1e152c35b9144a4e349c4549506f8a9641ba5d2c13905c60a3c5d24f219e423c8c79e8a3aa0a341443814b8b97163e9430f913aa3f725347e152a1a542223467291fb0e261bc484c501d8dc2407493b51738a9645ca950d2a10e0d4a8e38786110a8e37ac76052a181f240847ba4f0b99ce3c2a94fcebd1eda30aa8ead1d5237542664c790992375474685391f523a2382270ac91d1c294a7684c8cf49cdf39bc38a4eb982f63ae294dc7070a22356a94cc70d02fa424294bc13f028a1c82733ce670e294a5638a862319492e765ce870ca527197c3d9865ca00718242a285c69e0305dc780500f8e2a103c61b84f309de410c73b4be197c21c0c28b900f0c1a400a948c53b0a523b1a947c5ff227d4a364b88986a51735447ef52898a2214843915123883a448a943c71701f249f264ac7030a2e3252942c927125212742518722a507187c3588662984f453461352818bfe0d841de4f0d8d623c32759c5fb2401469e3818f5f195a469a8d1c6f10e2548de91b8daf23461c32917cdaf050645aa91fc32f247d46a65498a9503ca46a49174bff97fe3aca93fc3710c1a34b293bcc5b1f2a0da427151a3a34649da735c59f1cd549f638b82d71add49ee8da8706a4f32a4c0f28a94a4ef36bc91b8e9e9cf31ab434a916a9cdf39bc3cc8e78a4eb1044236527398063d7a938d22f152949be35891b49d0f460471a907e981340b420f91411d29438687087069e0309fc80b4f558e1a07dc0188f54a31f1c4c2ce91f69d571c4416481eb1d553fae73f8feb0e1a38b48c78e270769447e6ce911e99df09fc7398276998305548934e0b991a25346758ce71c1633043848cef1e02461c83f8c6b20ad2f560548bd499230b1471181610ce208ea669c57119a538de494892712f225ec8c384f91c6d371e6e38c911812316a7c7cf8f1d0d49ae8c3926a9fd3032c0be8fe8a4db1b8c36d8ebaa4d738f483f870b18ca460462c509d8e2a187c84e52698e0e123c1918ece9a171c1c193848f1a1540b633f902ca4cf408407c8f749f6b33547da52658e2e1b8c3708ee301f21c2a931c3690bb6174a930c913191d488e1b886e12445497e13f86b11ae9497638b82d50e2e0b9c07c8ee2984f3f3c6139056a13303e4384894d213131d609d8c749aeb0a2c6d78d750e09496e62b85451d8d496635791e49f371c142228fdf1f35495e6d08c65193d495666a85130251363e687853f0b1e363a618c0ff1861494e7b68ec6a4a31c5c6438d6ca49f1c5c64391349ec71c54208869b1ec53bae38b82c504223baa926c69b1f5d325e84f8c96a4970c6c924c32519a5)) (q (ReplayFast.packedGroup 6 0x457c5108a371d1229cc85a90b3268a464a859cf492165475e8eb8be6999333245ca8f409eff1c0c3068f7ea4f743f493d4c3fa1823e82636d1f51b5536366c68c6d2285373e0ac821919dd432e61690cb1b9e30fa612d0a920c14d0e2d08d6c99cb33944ab887712da457c8dd914f268534ae2128d2b0f0230947674c3b9e2a33c28bac70d04fe05dc0af81b31cfd367e45188a11c120fdc6cf52fb83724bea625cc4b22ea30ea9a7c3671ac939960d281a11cc94d360278159208d3b0e33a8e249877150c61d8ec2a69731e489752d192264b44383534990ee4d2280ac9130e0e21dc38289011e164052719c8771c654bee01792fa9c671c0c4458e32990321dc64051ed88b247b47c052ed848a09247465203972e480a833d06718b54056651901525d94d26381888b20622f6a968c70511fe394c968519397b6464a867cb0b1b0219548675347a48a228a8e9d1d314e52fc638386b5088a4ad2995d1f51dfd46768ce932aa5db21dc9768ca29c6740c471952ed9f7a33ac9768bf11c112f865778be0a68b47d498d9240a68738246754b95972a49029a0c70708521adc19885171a854cfe37787129b3f0fe46cf52e99e264ba285cc70d006242e299ecc8f2519309e9358c26a6732a4c54a90a903d2178c82b9338a3a7474c386533b8dde1c5a99cd26b23b1326e1128227193541062c790409d170a1c74553299a022c649944c9b9b9a326a931c54924c54846306858f242141063709040a48f1a6c9235337991a457a855d2e52155378e58c8de2a66b2c4466352238b36488a90ac2c5242944065899100a6670b1410d9230a66316742d08eea994b1c543138ca4a657331c995519d9a5249048ce5101a2024cae788932a97c72f8c62d4edb8baa3b6a997cdd71b294cb61628cfb226941062a5860924c53b662738ed897932c445438f11216a2f249574e979d2e078c0f387209d571c440b081f71d552e565ca8f46a5bf4b7c2c190409b571c541458daa97932f247264fdb8a963f6a995ce4d1a9d2fa65438be9180d4ca67878b111a9e378c72653279e7241d479bcd5715f12f7e5768bde982728648264f079e0e2a7460951c9923a47227a6cf4d161d336666c8f3697c333645815075a0ea3cda5efd07516052f9e5468aa09e5b2a2c7964f1b95162a82678ccf11e35387670e8f1a9e1f2cec7874f1196763c42726cb3b1c9942be31890ae9e473c8c62b4ce3872e338a7ebc5d51fad4af65f992bca64b15949924ba997521c42741ce830e154016802870e97cb2f945f34bdd97ba2f7c5f04f01841e3c0263ac2e518e93a3e7478714991b3c246464c31818630c26c7cbed1b1d3c266738f08987f2ffc61f8c5a9e5735cc79552fb85164bea69ccd390e1d4c9630485450afd3aae67c902700963aaa991ccfb246544769588e6aa60b4c1438a5245a48a0fb488e52998e1a058494c4e0ba636382a63ac27d059607ec63a4c27984e464261ec94d18794c86744931f9c8243ba98ec6b11fcd4c6e45183f511414c6678592fca62f370483d51d3944628dc8e94b9597d230e28a7c97b229e25e25cbcb97172a45825f4cbe917d645228cfcbf117e6452294eca1926113f967f291fea3f74a8c8fd929c995332a462d52c98a964b22730ce610e1d3d56386803103ee05847aa8769233d4b36370836f259936666cc8df6a62b47e453953138de21c4a97ec96525f934866908ef71be530b62a586af0cca30b46595311842e33ba8ccc7150c3e4662987d3071c7a45da7e7d2e11ced4c1e73493069ae33a246b84ff182fe3fc2983c96512da4c1c67a4ba982c20b145d44ec98e2207dc0248ec89e7b2a4c0f68a94a29b457c8a68df69c072e44701530994424c22812c9650e1628648b790251e7a3f3c6fb8a20a0ab1c3438a8e2301ae415297ece6925f94c367348d98971b07a482b519b9f76466a6c2cd8517194c2e0189242a22344447a55309a58a3cf2983c94d19454c1610e901ea607343413b4ea58e2205841628ea49d931c440b082c51d914c068d1898e9c172234672894d12ae25b438487031c1646ac97fd1f523c13a0e07c8e82a3971c0c026808d1afd48e691c870ca15f085c10f90af0e294a9668792a4a23b44746c083f32285408e814902323954bf64b68df697571c0c385804d17554bee0b0818ea5f316843894d398d5e34e297bd28d129e3f0a961ca2125852eae5d58e4ea5eb3b7493b52f38202411a7edc6131fb5385e5118e16a5e31bbc38952dda5ba1c3a977cdb9208d3a667a88e98a5db33ac65190a720254ade6eb92b6a5d704bc3aa812aa29345243868e3f0e1d45868b0870ca5d3339c9548900a54f244c9534c27984e328a79ed02923963cf451b51db8e1a09fc8c4907b1ea2476a671c57119c5434e38681b321a54b9e38690271c594b967f684ff024d4b8e175821704ed447e2b8911f21e134be77d84110e2a0b1466851bd8cba40b48de4ce799ce47244898f0a9b5736ac6974df7929a1c248af91bb1c7a25946514ee19d763b8438a86311bed4b866eb86c71bc12e3637192db171a17226c2cd8525b54b7e82084f109f6160439152dd8c12306a96dc6e305ae199296ccfc91c852ede16882d5204d3206381888b20623202740ce81176e41a27ebc5d91e8a3f5a96bcd0f22f54b569519044a5a71c5c1759286a5a33c2c65152cf8c12) (ReplayFast.packedGroup 6 0x42d2976cdd70e2a35e410882431d293d161b486ed0e22163c3588ebd0bae17542e18fb308a6113c6ce90f11d8d30f650c8c3d150d2fde38987111c7229fc382870d1d3a1c541458ae91cb21c0c99f871726da3a8471f88771e26240467392a3111a29a44c7821d186202ac4a68cdd1f86473c5fb8c890e22163c35883610e1a33540a1870b0dc2428437690f306d23d146eb86d10d9e30ac9768e8f1eda44248878ebd18f235127a2c1430e16322437090f306d21ac438883611d6e32dc2e18e91048a46f48848c791f692fde7c09317154e28bc6d98e85217e244c7859337253a3eac8719361216a2a1c6038a191fa135162ea8fb2a6d73eac5439367a1c64d9a74ec7130e223a841b0861f0da63a749b5842921ae35ac2c790a10dda36542ea85d91ffa31e46a28c4f1cf21ba431b8bf71e8a3e2468852ff8cd22fda9b5d33f0e2e0bb43828e590e064cfc3888db726da29a49b58a7f1c7225344c788771202339c7898f2125aa473c6d98e850e1a38fc5178a1922de40a47d587030e162a9c8718c8312ca223497f8fd1180e2a1c85a8cd91e1e353c7268e3117c23d2c7a38b9122194dae38b870b222e4c5c388536da67e1c5c176936d15d21c5443b8f131202339c9518cf126d64bdc4c791cf20f2258c9b48e3d0e222a9c99f8e59111a29a453f8e391d0a42fc50c9364a237418488d536d8e221c3c38985691d3a4da486b8d6b251d4dae3878711267e1c5c3828e590e064c5c88b5369a67e1c5c1768e590e061c2c99f87170e1e1c143889317222d4d9e85a9360a6cb240443b89131e1628b44a69337202a4a747e891911f564c548719363950e42d46f151d3945a474a9b0c71515d2378a750c5ff0e2535866b08714a01f490c74d4f458e2a3d148078ea09a8b3514627535f880a3aa26f1cbdf264e3c3c6a78e4d1c62378c6ab8af91ce939667e387109bff37fc3c08cb0a6531c545738db726512fae57c8beb17de49bc6c08ae9265141462a583310c26414472c8cd50a4214446b48dac9af31b4c6bc8d04a6bb37047164c5198a2389261ece17180d2ed6382869b088a2ed2745d16f1fa235c47e99211217e29ac79a8e391d1547868f08c3ca423301c64c91d724214d6e962929d193242fc79a8f0f1a9e39347188d0121c6475c50c9314983b29ac60350cd9f2a316c20e84e29793301c79a8d0117912f8e5868cc6993329fc8e352b79c9a4774718503f8e120d6c81f9021256d484685f9210a6533cd499452119e6a48426eed0291e6a3a2e7d592119e1e438c6a78d01223738c47264cd799ae3bfc511911a9ecf1c3c7b3870697e72fb45f992109e232c4c7884de39626378a663cb13198d37165888f109b132c446c44e319622378a796caef15f93d3e5768f4ea58b288c9624f0f96323c3a7e9cfd31e59471e8e38f2c9ae735cc7964f299fa63ca2734ce691c613a267448a74a00737ac8014b9197221c1a784cf090e0d47b622b91ec9cab39543825193a3261c5a64dc7751935486690c8716a42b485438b532da65a1c5a8bad1751b8938a61758e28a07f40fc3844f9187323e4293dc29924f53b6676c87089a83350438950bb81ea42ea83ccf1d1825315638a91b105164c1462a4f678ad218247b385171ec93e8e38786091f461c2c96e8c5b0a8a445476a52b7a56e426a801d29118ae316c1b49002a3531c540b082c505164c148d88cfa993f443457e90b315d93cf638292791e7a327c8d49079005e3a2a840c397210133fe85087110b1e17fc382850706c21b4c86c869b19fe441c6ee9073222a315c64c8be2a14f1c3445090a723ea382403c8c69219933fe38886d319fd4676588919c99a70c641918cd2a0cf419c3884e29843e2f5a74ec7110da6165474e5337929a21dc4808ce712ae1c1499b870897372e6c71a53258a0e38041948c051f12101c9928d6aa2431ad48908e289c8f1c1438487110da610447238c1d1bd14c5e87d87130ad24a3a7fac5070bfe369a8fcc3f11d694c8685a8a8714e64c848fc4e3b8e0a1c4434d86d31b4d3c1e53f8f06a4eb141c93a4da78e220d846578ddb1a2132d62778cb4a4831c1428384111c021c349208da10372369c71d8ff5262d3a5e0ae8e96972b411c78050d98e0a141c86c4c6da14e31b27e0cf5b1f813c2695a912318b5366618e8f7a97af05dc5eb4e5f8e1a477c72f91e102ba0f6c7f55275891e0c7c93a50d988964362809c4210dc219bc357861f1fed40fe1ad903e999329fc6644e55850208b472a531b8a1e14746a84b91911a405448989010e0a21dc5c8931b26a93e4e1b28f92a3c715348de4b919202223443b8913202a2e448f150198502083c80c532b90ee1c0c445903119d54bfe4b288771202339c4ab896d0e161c148af91d519ca337c5f692fe9c1722344b288771e162534651870b1c16335a5c8c88d0e062e44995533790ee4cdc8098d98a2f3259443b8ce7111645e47848b94a6b33c244b64ef1849e3bc261bcc371bd13e4687d83911f2148ae85a922b21653e4e1ad83d91f253d063888e251e814d5e76a8c5aa6ab464471b90ee9f97335487983691f954cde6cc8e531c6e240499b4ed58e160da42748ed4a6a71adc2a591b5083e18c49589140a6a3031c1408e7325c53d066a38eb6a027228c45090a707de404a5cac96d23a9464e7ab927ca68b21dc974895712da))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4428383611f123dec85887150c5618c4852870302861ac4386828b08ba47e494f8bef1bae34146158e8d05ae3db481685bd1d792fbe38883610c623e2438a870d05164a7c5f78eb30c5a1c0c3588cb7180236a47578e910a6e37a4160902d04a2355427782d718ee425c1fd4cdf91fe482496a8f21239e3c948b78e85205242fc7d590e326c242d45438c071fa24bf466f91f523c1454672c870b154e1c44389858f1d3a1ba492385ff267638e42228e530d620d84534898f0e1a21dc8b5869722a21c3c71f900511fe3adc3888e9d0e261c2c22286b122d6401447f870d22a21c3c71f8a2f14321a5c72c8aa7248e2ba43748e391ca62234534898f10ee3c4c36f86db0db22f2c97492d51e42473c792916f20523cac85f8cdf25fa3f44603917f21c64d8485a8a7f150d3ade9048eb717f2301445188a107f20fdc1f78f410c1648041d3922d2209458e38a91090a921b8435883610e1a35d482f8f0d1eda09649769162a54b430c2ff8d6b1b32431a94fd29f0e2147e606980df1e2d3ad638883610dc616fc6828d94980b2ba45178f131e423c9450c92d5239e45bc8148f2b217e223466f92fd1fa2301c8bf90e326c242d453f8a8697f31c442c786e90bfe141c1b0848f063e2fe46028eb507e647e43768f40a00b17fc7c8845f1ef5454672c87030e16050c74e87130e22163c2ff933b0a0e11143588361262e18242a59117264a45444c788771e261c2c389933b1cb21c0c3889317222e48247908e9d088a1ac48b58a1925aa473c826854b06c217fc9928c6911fe1bb40a18609267e1a5c6d78965154e491c57486e91c72141c729888d14d21c3437186d91796337c97e93091e5642fc8028e3f175633e4952914f1cca301c70b9191129a33aa732c7111c7245fc8719361216a29fc54352a58a961c442c785ff254a343c7278e651d7a36947b6935d0761401651690051fa242dc8959161180e45fc8719361216a29fc5435151a2a24a946888d0f1dee483c6bc8cb2a2a31ac4205841f185a45447fb8d79186d31a6304870b0b1e31a49528d0f1dee3a0a98fc70f0e1a21dc8e9931f180d4a7e6888d0f253d4a8e50c8ae910ee3c4c9518cf125aa473c83c8e85217e28b438789650e1a3c2c97e8e21204a3f447d590e326424d828f7cae90e2a4c247d590e326c2340485a9327150e3c3c6038d4f1c2e39348778e311bf647ba75bc7110d92141c22283611d6e33f48398da71fbe1a7434b86eb0d8638948fc871106c21b2467e8eb71a22440c65a51f9863e2fe460291f8a68f2ba443b8f13254633c478f8f251d0a42fc7e191cf15d21c5443b916f20523eac87193611a0242d49938a871e1e301c6a78fd11c9a457c71893471919440e283840b08b6440c62d4e9da67e1c5c17687111c7229fc382870d1d3a1c5414587131cb21c0c99f871726da3a848d888771e26240467392a3111a29a44c78bf7204203e40809099190e1c2c4b192bb25ee43144a68c6302b242848e78c7921fe3a147778c2b1df6447c89f83971ad63674693513f9c7a1c4471c8ae90e1a38fc534901523224b148148fab1e6244fa777d33f0e2e1c143868e590e064db48d88bf7190e318c38980f90e16428463c86e11d3a1c540ac80ff020234c4862828b0d623bbc66083971ad636748e28ea9235e3e92660ceef1cb21c0c99f87170e224db475087130b1e2fdc382870d2362321c07c870b214240843708ed506c233f45348e3914fe21dc789898f1202339c95d909925464bdc8e790ff1d0a3a7438a8159214638f44a680ff020234c4862896305162ba471f888d19821b8421487150e1a056463187110b1e1ac41568bbf1d2a480460091bd1df218248e28fb71cd933066608fa523a2362c67590f123224b148148fab1e6244fa97ac0f90e161b84214902119aa3ed497a513f954e44fc8718a2f26c2332c7cf4eef8e223964381933f0e2e4db45348e3914fe21dc789898f1202339c5fb80f92576426495192f7239e43fc74287050e1a46c4643870b1c7a3a7438a894d020243144b18ae91c7e22347778aa7055a42fc6368ceb23224b148148fab21c64d8485a8a87180e286470b4bf78e261c442c78e3914fe1c143868e9d0e2a0a2c5748e590e064cfc38b936d1d4246c471f88771e26240467392a3111a29a44c78bf7187a3e0487c90fb262e43048628d311d6648045538a2f02b23be4305894d19ba3f0c79291cf1d0a42fc8538dd70da21b3c9768e63250a482c5df8e6d00f2244c4508eff2452332c94e936aa14f3a745748e590e061c1461e8f81154e29a43888e3914fe4c5c517870d26da38fc4c788771e26240467392a3267e1c5c5fb90c1129a33747928e85217e3f0c8e78ea10e26163c87d92011df243e4698888d06c233f48538cdf266e4a747d590e326c242d45438c0714323f429b5cc0726d530f638987110b1e1c143868e9d0e2a0a2c72c8703267e1c5c75086b106c233540a1870b08521b8485086ed21e60da461e8dd70da21b3c7a28f6d25da442463c8f8b0c6218bc74a8d6b221e3acc7d94c3d94d21c4471c8a7f10ee3c4c4c7890119ce3964381814325764a8c97b91cf0e1638f44898f0b12c610a437090f306d20d84389858f267e4db47508cfd1aa638848af90ff1d0a3a74574870d1c7e22344a6901523224b148148fab1e622a9c8719361187a) (q (ReplayFast.packedGroup 6 0x38046df527d842249f2998d2f9266242549368d8a9dd73bac57c51c78e161c1c9948713248e1c5474e933b058a03e45cd86f314fe1bb4374898f10ee3c4c9748f2125aa473c50c904d15d2394c489870d03ea07c47a88aa7238e18c4317862d21be49749438d6b25f22be490c8eb323ee1c3c5178d8d0e0638fc8d493191d15471e74e870d154e1c2c38393290e26491c38a933b01f22e6c3798a7f0dda1ba43d4898f10ee3c4c9748f2125aa473c50c904d15d2394c358891312ca35d48e38391072a0e5c2fa85f31f221c0c44688ff1e164bf496191551ca621dc78592fd111a1114776870d154e1c2c923871501f229fc7898f2125aa473c50c904d15d21ac44b2854b2226152c72988771e164bf44468703248e1c5438686b11aea11147768aa70e1603e453f8f131e424b548e78a19209a2ba44b28bcf039a168c77b8ee0979f29ac5c69309217e4c7c71f8bcf04222be480486d924da2f2c0e38a931f51444e791842522263b846b781c7039a08445498a6b15f2362c742930925461b6485f8fab1c7e2f2c8718e02a2ab1c3c5178e3f1fa235c47e990bf179e084457c8e8b16122c2c92282611f06228c9b151c78e263d443d486f317361c2c99d80f90e0e4ca422286b1238e182490c9201084a4be48f751c7931e21dc78992e925aa473c50c87072652394c489870b0e26491c99d87151d3a0b1438681610de603e499987a90d6235d422291c71ea2141c38391551bea3dbc97c9331212a49b469551c78e06463447f8f0b25fa4b0c4468aa7173629fc37686e91e42413457485070e1e28bc71f8fd11ae2471c85f8bcf04222be47458b09161649141308f831b3e412492b8a6b18094c6647f9318a6c7495c8778fab221a438c7449362a01341bc7dd9009197e330c7098378a63f2ba443b8f1325aa473c385871501f229fc7858a191e4241345c690bf1ca64bf4984854b0d6225945168bff1fa24d5410892a3263e36848eb90e317d54d562a592872562306e6168c1aa3df444c7704bcf8e1a2a9c0fa870b0e2a0b1407c8a7f02c21ac44b2887724ba4a1c8528bcf23162ee457c8a6b1f06495c8f75219a10a182484a9200a31b03e4982918ca667070c9994b9b8dde1c4a6d1cda30e0d4ca638593290e06050c389933b01f21c1438386b11d3a1c345cd816105161bbc379911721f2019c8629193241a187c386828b028643e48629219186202ac9aa4b9b931e21dc78992e91e424b548e78a19209a1c14385871326764ca43818aa7028622343868e9d01f2240438389650e2a2b9c6db861f0dde1bcc3d48f91222e43e4033919315f249bc5cd8b971c7e45e4517928f14d64adc4a68b90972f1c2c07c911700ce050c87c919315f236dc4c788771e264ba479092d5239e4134553870712262594386870f145a4a3c7e8917914d62e5c8cf8e4124424d6a5cdc91310ee3c2c974870712ca475497e8b9b26b145e657c8aa714fe3a2a994c7050e1a4ca414587070e26481c8bc91b10e164cec0a18fd501f21ac474e8eeb0de643e490a9219218a46a461880ab0c3e4d566448c9122cd4ca638a87071d3a1c2c382871326763f548bc870d240e46c43798cdf15f2263c43b8f1325d23c8496a91cf143241346db8ae71f8e29ac553891312023c2c4b28a7f171a42fc99490e326aa21dc974870712ca263c8ea894d1f194d5698492b71f56253499c52b79c2e4d6a5c6cd731d0a4c245498a9521522e3497e4cdf828603e487c9192a2f33f5438990310e164cec4808705131e21dc78992e925aa473c79087071d3a45e487f8cdf256e222c489870712ca21dc9aa894d2655337e38387052062263c480917910ee3c4c97492d5239e3f1c5358a1926121c4c37987151b6e2b9c5538f2121fe222c7ea870d240e38fc48989651d3a29fc6b990bf19be2b9c55387070e0a40c44c7890122f221dc78992e925aa473c7e38a6b14324c2479090ff14fe35cc85f87130dda1ba43d486f30e2a36dc7ea891322e6454470b9315143224044b28e9d131e475c54390e320ea3c3c6a78e4d1c622f7c85990b515262a5485481e920ae4b7c4a68e3299bf28bc7e88c0723ae2a1c87190751e1e353c7268e3117be42cc85a910d15262a548548cdea56f3f1c5358aa7072218349a7870d240e38fc07c8a1925864c247758af91c2e4c5464c91d721c6320c37987a90dd21bb453f8a87184a36dc79a90511e1e44346a790b3256d414630f926f22e637e48284c2595d24d849088c252169414635890511ba649642c18ffe9dd703e43868eeb2662424c85d81c523ee34c47a88fc099bf2e3487751519116244c383896510ee4d544a6932aa5bf25e44bd926b17da4b7a7eac6ef0e254d3e38183d9269d32e670b93149bdb1c4438a8ded19713a7674e87069f533ea4701c87715d24d8468090b5264e2a1c7878c071a9e385c72690ef1c0638c272ccfab21c64ca279bcb0d1e6e3d3274ec71326760bb438887130b1e4cec74e8507088a396481080f90e16430c37090a11db23b5487892a50c5a3f547768bf918b5396638887130b1e3a74923933b0a0e396486190a121e24a9431691629cb32a9c74e8713248e2ba4388858f0bfe4cec71c85071ca63964446870306c229a44c788771e261c34385896522a218c4317862b0c5a35ac7c49201143218243878a2f14fe38fc75a8cdf2402) (ReplayFast.packedGroup 6 0x2be48eb8a8719be438c4b193451735492686b8d6b214231e486e86e923e61bb421486b10dc218242a590131fee0cbc924857f0cda36fc6dd8f5f1f2a17c41ad83691d7e313487a4fad8e264ca485090d723e61ba437992470e0a1bbc376842926761b845d98e9d06c217fc2c78cf718f235ac73c8c4f1d6648047d690f51e1a4a0c2e285bd19be38bc639850d208545a6387860922893b1e85091f321ae187c21486b126761b843878d390a960bb47fb8329065e3b1c3368f5f0c6e18ec31e8f9506b63cfc84d91691dad36661cb8d9898ab43e462a4bb38e264ca438190a11766488c8638bdd0e0d493e849924e97673a74994871326761c0c3828bb30dde1c341458cad0f521ba48e18161058a4c1474c8d931baa1c1a74cc60d07221c340e292f919f634c474c8f5aa3871c340b0933b0e061c3c8e18fdb25f2364e162821122b2090c6c951c38e06183485086e107221c3c8e18f992196152c6ce8ff31efe4c6c7c94dd58e060dc430690a10dc20e443588bdd0a2e4d3c6ea91091b3a44547f390cc995b4ca438986e9192a1c1a5d9d3290e261c543748707192b187c38183710c1a428437086ed072232545d9934f0a9232b47864b9ba0ea2f7c5cd50cb8e1e152c35791c30dc23674865870e992b1c0c64a832b21b92e3e5c7918122964d8a92bd16f15d240a47e990bf26ce457c4bc897b229e461c27c925720c23eac79a90e31b794d9e57493091d163f445848b0b180e19fc13091d7150e495c9b34f839f06312c62d511d8c6244746ce4fcf8e2a4b6c7e75363a2be3a2a72cd0bf1cb136f66808b9b9e1e38c472692d58de6353a994c70726521c4c92387151d3a4cec38580f915d2394c4c788771e264ba496a91cf1e421ac448989650e1a28648268b9b0de61ba43768a7f24fa2be46de8391072a0e5c7c8888d1b3a2a9c47f8f0b25fa4b0c9b1870726521c4c92387150e1a1ea43588dbd072a0e5c6ce8d75088a45ac379870b267603e47c888ff154e38142f985f50f220e4487d8e9d173649f48e3850710ee4ba4489898f23ee087460d90090a961c2c38181430e1a058499d80f9088a1ac41b0932518d24864371926d1756071467c9244a013402493681c519f62f045cc50098a9636748048d8b1e45306e2a592470e2a1c343588d75111a1c0c38580f924fa058469c8e6117fe306c98f90b70dc649b4535912b038a31a46f39244a6c71c3c5178e3f1fa23a2c6b88b0916163f4c1308f831b3e42fc9b15219985a3eec7c35245978239fa6dece9d0e161c4c99d87072652491c38a80f917361bcc93e8af9058a29fc37686e90f52263c43b8f1325d23c8496a91cf143241345748507088a394c489870d1b7a18c434090df25624be455392451d3a1c2c389933b0e0e4ca49238715173636f43188aa7058a1bcc07c90df25f24ac46b786810c5e49f457c87a9131e21dc78992e91e424b548e78a19209a1c340b08ae90a0e111472986b11226259484286090a9648649478ef720de36747dd8a6b06da433c381888d1a7632bc1458c089a774b748d488ff1bb63c2c62d8d3b25fa311c94992b7258e359c87783af114549163878a2f1c7e491438384450d6218346fa8d9d06da39ac6be8d2d0cb24a6c6d184912515491638191a911fe32bc6ed8f0b25fa3a2c58592451b02194c6df835b0bde42c26dece9d0e161c4c99d87072652491c38a80f917361bcc93e8af926660b1453f86ed0dd21ea44c788771e264ba479092d5239e2864826870d02c22ba42838e530d62244c4b28d751b7a1c3c5178e3f22de3ea450c898f10ee3c4c97492d5239e36f4517916f0e1a1c3c71f870726521c4c92387150f521ac46ba8e9d0e164cec07c8b9b0de649f457c91c726660b1453f86ed0dd23c84826816115d2141c72989130c1a3f1c5538c81231a23fc78592fd1fa23a2c6128b0916164914633835b04c233e48074c81943221dc78992d5239e45bc790904d19024d3c97e8fd118493ea6381888d231a23fc5538f0b25fa3f447458d7116122c2c9228fd304c23e0c4519049217e495c5358fa8984b1c3471f8d711fa61bcc38a8ae914d6301c8eb8a871e622a9c8718c249b7b1c1c9948713248e1c5438687a90d6235d42228eed22d6471c74e933b0e1603e499986ed0dd21bcc5cd8161058a141c43b92e91226263c84286090a9636f438392470e2a1c343588d75088a3bb48b5870b01f205845748e5310ee4ba448992071bfe0cc48b98fdd037649c473f8179251e29ac8188f9d18c2109467d91ee9f3b1c1c22286b106623f742a58609210a486484a85fb1f3a1b647dd906f200e0f246145031954e21dc7898f2125aa473c50c904d0e1629fc74290bf0e1a481c71f90310c1225944458c81269e4bf46fc930922863eac8718de320ea42d47878a871a9e301c7268e171c6243bc6808eeb11fd36f69988703111a463447f8dbd1c7e2a9c9478eb31dbe47dc10e8c3f1dc2071467d8d3117313b8650c898f10ee3c4c97492d5239e1c1c9948e5312263c2c97e8a6b26124b0c74e870b0e26491c38a933b01f21bcc842854b266218245cd927d15f2471c3d48f21209a2ba422286b112ca1c34770926d1d4a2ea477b8c2d1f7641844a685e31c12335a6decaa7251e29ac98f4b99973236f266bccd7242147de2a5871524fa1ac43868d6f2562388c96d8c2d1df6))) (q (q (ReplayFast.packedGroup 6 0x3a8475a87050a0e1114389858f1b3238ec38a92a50e121c1c75a8ddb26521c1428384450e223d747f48ea10e26163c71d8715042e0bac6d38dd724ca1b243868ae91f8e223455388771e26253478a92e91f8630ec729891311fe3c2c986930f1e3a38fc1b080f91a0a0b5c53f8af917f2343c75e8dd11eda44c471a8eff2366263a6d3c7090e0a1c44389858f0e0e111428393290d0e369a77fca19145e21dc78587111c7229a44a687092652453487f8e85217e4a747d58fd11dfe438c603910d1a022a1c7a39327216a3d2c73a8f4d1e22366c9574bf98e0e1c14222850726521a1c6574ddb8e261c1422285071bb61a5c5fc52a58e16428486192a521e2318c884916325e63c0275ac7111eba3fa4750870d265205dc38386b105d61c241b080c7236238a4389858f1d6a1c2c37091090de242843768c7926a21c2438991091d2634429a8c71526a2373c7b68cb7190e3af490b8dc30da21b3c2ea85d71f66335477e8f81192216f48d14eb58e221c4c2c7870d265238a40638ea102ee1ac41758361028603e47028c911a221c5410b93511b9e3ad47b68ebd242e370c2de91a32366445a8d1d3290e2a085c063870d05060bac8d191e9218204b46448bad1fda3a347c491bc9a231c4c3888c910c16163c75983610da6187c6e48d11180217642df8f8925fe41b2688c6b10e220d846884fe98e0e1ac499482eb0e121c441b0870f0a963fa43828507088a1c4c2ff858f0ad2182499286871cc237b46578da7042e46fc6eb92651f753fa63888f5d0e1e4c5c2a587070d624ca417587090e1a031c38985ff0b1e34e4378856922d21824347868b240242dc1948fa11cc20e547f4870b0dc210a48208f0d1892316c9af8c3518ae3b346318cd523593d763818fc70e213cde7a78f11255e393479b8cc69b9f4ca46e7870c9b3317fc6cc5203a3a6301c90191909ec7468c7df4d178e2a187c38484111a2e3d8c73b835b1eb9478e99486ef1e0a39ca75cc7150e1a4ca408080ff1a1a1ac4810821719de4bcc38483610e1a4ca438a827f0852056474a8c7b1d7213a48f14bf5844a089c1398c3ea4373c5c092921b19aa2fd4885534b8e0e406c9a590dca02b25944a6888d202a21dc9748f8d12021c1448987070e1246ac71b8e0a9c3b47ac70e51e7a54e47aa6cdccc71c994ca69948708974f2e9c6cd4c918bfe163c9004df7a61a37da9a5c7070d624d2a72cd29d1cb130767d591d71c723072994d3290de21c4a7adc7111eb633ec38881611bde2ea467c5339a16642d499c910c9cb32b9c7958e58a2c736748b18c569a23187c68852e7996e4b9a688c7110da646d46885329a6521c1a618c70d051602ac6188c9123cd3d668628d3119f63d62994d3290e261bb499d90a11c7a3a744c788770e1a253453f8dbf0c6218bc30f862b0c5a3674878871518f235ac62e916902c20b1471f8aa72582334c80f870511fe482428392a5210a37d418e8a6b145e223491690c91b42364c57c8a190de64d1a6dfca7f129a4ca438986ed0d624cec8508e3d1d3a263c38688771b7e1c4c99d932921422ecc74e870d0dde491c3828ec70de646c478f8ef11be24cb278fc7132652286443b8f13129a30ec4c78f1f1e2a491c4808ce71f86473c826870d26763a745d987051d8e2a9c71f86f30dde36dc53f8ae7227637c484c8af9185e4d1289dcae717661c3438992470e0a4ca476391b1214247cc3798e9d26762e9437786e12276071497c81c319f6427c78b81331f5a44242a4905f1eae3c347b68d6f0ce20b3c127824b05a6409c75680dd01b6035474d8c7121793eb6386871326763a745d99329248e1c1476391b11f5a29ac5538e3f21421bcc50c86ef1b6e29fc71e90dd18f249245179336a2772b9c386871326763a745d99329248e1c1476391b11f5a29ac8508a1910ee3c4c4a68c3b131e3c7c78a890119ce3f0c8e7904d154e38fc8f986e90de61bbc6db8a7f0dda1b8471e913b2212166c911854920be3d8466f888d1e1a18f44b186690cde36ec6cf863719ca33ac79f92c32612464478b8fd31c2e3fb485f8c07207e475c5438c5b21c62e6c85a92710a1a1394768513b95ce1c34389933b1d3a2ecc99492470e0a3b1c8d88fad14d62a9c71f90a10de628643778db714fe38f486e8c79249228bc99b4dbf8e2a05846df913b0e0a23fc90490c3088a43c48b5925f0d3a3d4c3798a190e1e28bc71f8aa722b62be488490c7254a35ac6fa831d210629ac446922d064636849a34d938e1a424c1218c8705da35ba80fc713265242846ce862d18f218bc6b58cd30e1a4cec74e8bb322d2187c38a82c502c23174315863108521ac4370828b203e46a48f88d930de648c490690210202321c76a8d311f4a46f28adc705088a141c386871502c21b84108915b22b24a1c77d824304b238046b78f0d224640842a19356a2771c4c99d8e9d0e2a0b143868161265210a435890a10dc22ecc14593051ea61c3c8d491b11b2644ec8848c791f96040464390c51a623e927e5c6f30e2a058416293331f9631527a9c71508521ac43708c2f1ea63fda6dfc6ef0e253bc621486b12212459c63c8639189d4cb6108932d1ade030c7785345945e3a2a99bc98f10ee3c4c4a68f151202339c7e191cf22de30ec78f904d20523f4c85f87050d62244c8978f0b111a4cdc7e88e8b180e) (ReplayFast.packedGroup 6 0x36dc573931114d630ec7e293071e3a36cc929860d111a405494e86ef1ade29fc1688d730e4242fc93c8f351f56438c6808dc5255e393499a8b0d1cea42d45438c0719964c4c87752538e121c2c07c9329018e3ad43868c7d23623fa40bb82831efa09dc14d8f630e263e445d290510e2a494c2a685490dde35bc1688bb70e42080c69b8fb718c21c340f8932906ae37bc91c924307ea3a8c0e481d32371318662b8c611abe489c61f52538e121c2c07c9329018e3ad43868fe918fa05dc1418f7d04ee0a6c7b187150c3e1c4c7c88ba5246a4ac46c586ef1ade0b445db8721040607c4929870d0e4207c499481770b3e0d5c2e881e5247240ec1fa9242a4a743c4994868f1bde334c9294b919b4241fc8bb8f1d1b66305c3069015253a3cac85f8f350dde29fc7d590e31a0237149578e4d266a2c3473a90b5150e301c66593131721305e38492350e2a3fa438580f9256231f4386861f225a4ca40638177050609dc93d8c5b06b63ad47be829b1ec61c4c7c88ba50dde35bc1688bb70e42080c60b85a123721c3439081f1265205dc6f7923903a6490c1f7903a982f4ca491c8c1724854c2e9859238a6274c4c4c7522799f6489a9a4d3290e2a31f4386861f018e05dc141827724f648d43838fe90e1603e4958912d1c121c4c7c8894d12ca21dc9748f8d1e263c547e19051145e2be471f8db715ce4c445358c3b0e121c0c44593490c1a33d49a78f1d1b66354c62d8c651cba335428a8a19260204b48b791bb1fda408c7e88e5f1932301c8c891d718723cc47a48f35199234047838901088a1a6c93a4f07a6521c54489870d1c7e36dc573931114d6253443b8f071cea2c346638d89255e1bbc72650518e0e1c2c82881430a961c5491a8fe901f24ac48a0871319ce4214212909520de37cc35b87090e1a4ca46978507088a1a6c30f927523c941463898715246a1c2c07c870307221ba48284ce78e2618242a5923515f23fa438580f925622594386932918fa05dc38a88771e26253478a87090e0a240414180c7174a3e4467386af1efa09dc30f8569185a496438389131f86199414d81ab243a382478586711ec63a5c875926b260e4cfc5538d6f14fe0b44390927903e2466c38a8db715ce21dc789894d1e2a339c7e18c3b1e3a244c7858ca31f1a46ac87f931114d63a1485f8f350e0e4ca419492c71432302c9848fab21c634046e292af1c9a4cd45868e75216a2a1c65c91911e06263c8ab888ca337466c2cf859b212a31e491f50518ad21824381934f0dda414291acfe90e1603e4958870d265231f43898715250e38a4382869b0e0e1c5430f87090e1a4ca47148705246a195c7f48d2f0a0e1b1c69e831f205e0d6c6f48c231e6531f638a871318fa1c2c3848d4d21861c3c304854b0ad21abc5ff90130c3e42843709003228a1c1a6a6c7051a9a1c1c389870918fa1c2c76387149a9b1c3c63e870b1a9a1c1a63ed32918fa09cc389932918fa089c112903d0de230fa81ec70f0e0e152c81e8702a3cb18242a5870923ca1994337919b1b0a316c2d0835b246637a2659c70f2652187c69c84450dde32849568473196531f607c87130e2a1c1c9aac70f0ad2187c99486af1fd24ac4304854b22d24cfc95693551b164252988d32926220bac99d8712a6234c4499d8712a6231c1c35893292622031c63e87071fd21c2438687051a5e141c70080cf019a33ec7508217058a49940b0827f1db2388c9949311018e31f43838fe90e121c343828d2f0a0e38043898d99019e033467d8ea1042e0b14932836122da33847f0913921ca418c68f8de918ae465c8db854918b6306496b4e238e164b2c8748e231cae35b49278eb89db34ca498880c718fa1c1c7f487090e1a1c1469785071c021c4c06780cd19f63a8410b82c524ca163c387854b0c123b6499492f122d93b6676c870aa6234ca475082171fd20b14932870d02c209fc389870906c24c446ae817702fa05ec67b870f190e388c8c5854b1e4e4a3c3578efb0e1643dc96490411c361c1c84d842925da46f2750d3290e1a3a840bb8fe90e124ca498b80c70e0a1c4c6cc87150e0a4b2c385932918fa1c24369836104e6427430f8d6104ce48f47b691249d433a8438a9329262e031c38292cb0e16050c38483610a0e383481086d31fd21c346978de918fa1c1c70087130b1e1c3c978854b0c121adc95693531a1e37446a58d21256230648575125a24a436a98bc7090e2a1b4c75087130bfe0d847f493290e1a33dc98b85071a5e4b2c6f4870b1c0a38ec8248c1f233133de389870906c24ca43868d5d02ee05f40bd8cf70e1e321c793928f0e160e5c87b8d6b222a386c64553178e0a1c5498b8ea10e1a46c47f4932905061c2438985ff06c2317c994870d020203fc6438dcb2606055c7394c5fa40a317c389920526521c3414187091d4217fc1b08fe91c761c2c8f18225044e430470d8e931f11478e99491e304ed317e62f861f0da6163c9948e7324f63db46878fa698bf09dc11282271b96430462f91b324761c2c3838e9323821ac4214921aa62f1c5438786af0e261c3c304854b1d42163c98b85690de22ffc7d0870b0dc2404c8994e3b81f238147c48eb59fda140478b4ea19f8e1c0a988d3290e1a05849884fe99fd24cec3894ed98b8e44cc76c84d319613fa6383932905d61c44384870d1fd2)) (q (ReplayFast.packedGroup 6 0x359476691cd201537ee381805d1c222c245858dfb2296097c12e8261006e41ac6838203040a04147dc92ea9fe31c5c06780cd19f63fc492852b9a54e244c383870511fe394c8688e20a3071c4c02e90f723061c0a613cb091616097c33e8c269a834a9c6a0888ca6534ca495c82eb26761c4a95cd2b926761c4a95cd3292572085c386925b04fe1c1c358915308523fa4162926502c21c24988871321423c046dd9109244a334474a8c791df6443c8ed8fe925720b1438693290e12496c383931123fa1c0c38991531e0236ec850910918f2058410b827f1d2a05dc358842924ca46c48d490e91daa1bbc9288fa51b1647148de8d6b19a5476e38285072186431c6b5831d23b63b2a780d3290e1a3fa495c925b0e26085c16290931e022e5497981c52461496e8a987090e261c3c99492b9042e3fa416292650e0e45a4850854b0e1a0584994827f1b3a3c347a9863f21ae496a8a9c70b26233fa499492b9042e1c4c98880cf019a1bbc79d53119fd21c24386932926221c1469792b9042e1c1c13f9153088a141c70086b10e260b1493281611c0a3c047c193290e1a4ae48a98f0104fe05dc9718fe90e124c4438282170e0e11149a7871301f20b14932923d176a3704633907b0dde066c67c8d6d21122f5467d4f83a44a3a548ed868b1f05476e386932902ee319c1ad8cf923b5454e994870d1fd21c4c383870926221c146979153257130263878217058a35b493e85a118124b728a9c705265203e410b82c524ca1c3413f91531966462a9a7c7071fd21c24386932926221c1469785070e061ac42228e011bfe1c4c1c8860d269e316c2a191851fd24ca49888705257203e410b82c524ca39ac37792869cd739ac6c5906d21e237d488e53118e1a3fa499480f92572085c16292650e0e4c4438991f102ee406435891b126aa46a467d861f18614d569948217058a48c28f8d3290e1a3fa43898707257203e410b8161058a47c438393290e2603e495c821726a947c68f891538e1e1adc2a5916924ca1c340b0932904fe15a499892dd083e19fc60486670c564a1a988c0f925724c447f4870322a6487c8a987071ba61bc43894dd38e064ca495c82171fd20b14932861f0e1a05dc80c912d018e1ac48da8dd301f209fc9718f63174a05843898f910c1a4d3c62d8e5d19aa04b47f68feb0dde42945e6521f8e263e443069329058a085c3868161243e48940bb8f5b1ea248048c79342a2a71c0c383870f22a640d295cc709257232849948c95043e1c4c38a8dbb0e0d4ae664a92b90e264ca43788bf4a573328438a8713192a18c4994821f0e121c1c38183910c1a1b8421492b90a2e4d3c82e90d5064e11e46544ca18e0e1c4c3858c95265209cc70280f9043e18c47f4870919424ca464a87130e1641443788bf4a0a31c2c828870d1fd22e949948c95043e1c54318926f0d621c4c1398e0501f2089c63e81770e0618349a78f5f18b6459c2a1912d1912109496d86db25221c5464a86312652087c89686d90dbe1ac48b38c890e261c0c30687090b3e47fc70783df07ba410c6218e6ea52343c49488c5d08a60cac6718dcb19f648e469981b7036a0afc94b8dad1742377c6a44ca199421bc45fa4ca18e1a4ca43828d2f0e2a1114650869b24ea1ac437487030c1a4d3c91a8f5f0f4e1b7c36c8fcf1ab216847595051a652325410f87150c6249bc358871304e6381437480f917da41443898c9526521bc45fa50518e0639743068dd319aa1454290851123fe35940968fed20a23dac7b992010b7631ba828d1671b5a109423d854919a6315a64ac7070e2a187c64a87130e12414485086e10e1a4ca463e91f321ae36ec714870521b21a6c283844521ba3c8c81c85491a2e18ec7864dbba1ae1ac437684290dd2187c85086e122124a0c86a8d6b21ba31e43348dbb19a6422c7ca835b06d23b4c75f850d1aa13256994905118fa325478c80f90e261c2485086e10e1a05dc38a8fe90c3e1bbc37492ad1ade1c1c37886ed0d62435c88492831ad6437463c8dbb21b2334c0638ba51f7e422c75a8bb706b64c2a789c66f2245325638990510e2a1c243748c950e0d48d69a78bb4a0a3414451792351fd21c2c07c92b112ca21dc789894d18763c549748fc31f1a49ec9688cf51e3a36cc553931114d61c3463e8e3f129a259443b92e91f1a3c4c78a8fc325a233d438a87070e1228648b790290e0a2be499481770e2636dc5738fe90c3e44b434d844524ea29fc920907f1d0a3eac37791ab217e438c7e88bc8976b187c8968bb4a4f725344b2887725d23e347898f151f861c1c8288a2f246a2be47f4870b01f24ac4386932918fa05dc71f87130e2a36dc573931114d630ec3848283018e09dc30f912d24f638249a48aa71722111434d927514fe368483f8c1722ee183478e8db3111a3a145ed90bf23563cd494e8fab21c634043778dc5255e393499a8b0d1cea42d45438c0714323f425c8c70d1fd231f49a48aa70e164ca438a861f018e05dc141827724f648d438380f9256244b44a6896510ee4ba47c68f131e2a3f0c8288a2f15f238fc3898db715ce4c445358c3b0e122e44489887712023c2c3868fe918fa4d24553870b01f24ca4063817705063df413b829b1ec61c5430f927b246a1c1c958912d1c121c4c5d28f13129a3c549748fc320a228bc57c89651c7e) (ReplayFast.packedGroup 6 0x38e45348a1924c20bac4c78aa71226152c2b48d410e26163c1758ef30bfe460a6a0c8ff1b62350497e8e2123d64114987904d26123a147d590e3129a328c8698c83232232e454390b523ba3ce478886d30d363fd2788cae914fe1c5c07c87071ca62864175898f154e1c4c651919119722a1c85a8e751e22353c7268be316122c2c13092130e0601740a1902b225201cc8ba517f945e3c947428fd1180e45fc54390e3190642d48ee8f391e6e1b4c34d8ff49e6f244c3888db11c7229a438b82eb131e2a9c5748f371cea3d2c7888f471a9e44347268be3129a309a82cc27f0e0e111407c81770b1e0bac01880c722fa3efc82c92e3211a1c0c14d8cd50c1a376476090771a1639ec88281b522ca4992869c60902ee09fc86987110b1e477c8c0918724d6389c8ba85d71eda3d4477b8d051b21484e5848b0b0cfa19fc33d92130e0e11146ec833122e241c46fc92889feb1c442c78ff4a3f71c5c8fd87110e2a1b4c208869b194a1c1c86b87130dd21bb4222858f08524274358861f2696356c2968e770e064bd433586691a2a389468c92011b920d7c60751fba3f61c5c383870d1b2e05dc358827f088a28649308e3f1f0e28bc7928e3d1ca61c4c388858f1c7229a4175898f154e244c4a68c8f14fe4b647428703111a01749538ef31f8623fc8e78db122de37dc8148fd11f56301c8718c83150e42d47968d5719b22f8438b82eb00ba1c444c791911946258c2ff90a505ae39448258f771a0a04ec03892e697c344347a38f4b17c233fc79b4f2d8e2238e45538a7f0e1a38fc5348a19145e1c1c7298713088a1c5c35892d9111a4a9c4a6898f122623fc6d88df71fa2301c54390b5191e3f0c8e7916f20523eac87192611e4a3a14641870308521b841758af91e5a47744b18f392096050c7f68dfb1b8a353c7268be31cea2ba4208869b250630cc93951fb8e2e1c1c3868d970d6228649308e3f1f0e28bc7928e3d1ca61c4471c8a6905d6263c5538713122603e49338963129a1c0c446805d209e4a9c84c8a7f23f64c247e88e851f56301c8718c83150e42d47968bd71aae23fc66c8db1194646448868f471e962f8467f8f369e5b29fc71e87071ca61c4471c8a690e2e0bac4c78aa70e26244c57c91dd1e723cb402e870708521b8437484450b1e0bac09b80c71fc63b7497a92551f6a344c89e8ecc9e5b23fc6d88ca3232244347a38f4b1e6e3cb46db9100a5b31b842c787070a2e18345f992d89f0f1c44820cbf10e0e1ad438986e90dda111438986090b1e1c1c37090410852356c6c78f871ba23b0c7844d978e2e0bac38987070e1e18246cb8705018e421c6cb870d0e0a0a0c063803120fa04dc8348e81120229fc516870f0e261c442c78e3914d22864930871705d6263c55389130e0e38f46768d8f1d764aac7798fe3206e258c99e80ff02024a846d88bbd129a3c949818fd11e36480c7428e7317a2438c6418a871eda42d465d8705018e057c72a822b21d62ba45848ca317be41d48c891111e6d421e38580f9255645f484690f70e0633548438fb106da15a47b24d978e2e365c38787070d6a1c4c2b484450e1603e4304871105d61c342a592071a723e6489b8bff0e0642dc23a8cd518d201748158fa12396493413382751bce1c548478e27269a35fa89bc70f226e1c2c07c86090e22163c383854b1962343c77b85cf1ba234146448d350db21b7c0a18e83241e350c8708ecd216e12442468d071a2a31ac60a90709b2f1c4c3888c518e1e1c1c35a85690dd21bb42228d8f0c12163c370904108523e646e88f091ab63142773cd8f0b1e1c1c37090410d6e37448379071256a343c26984d119aa102c9598ee6a6831c3c38391692681322638787070e060cc46a18c890c1245a46cb8be518ae402c7078e5a99771c5465d86d301663fec6678e071a1d4d069a0870300ba1c1c21486b720821b8438a84111e261b4c77a861f222a340c7c78c5b06de0d6495a90f32022115469152958e2a104434d92950c3e1c1c22282eb0e1a1c4c5ec934b190e1c0c02e8fef21552f665ec8c93170d34360638283006204dc0fb82eb00ba3c5c74380ff020234345cf4c098e1e1adc38b80f905d609fc10b81611ade1b8c2a58c0897531c4438b82c502c2085c13f81f705d6033c0668cfb1d922ea46c18ea521ce2f1c37191469a5334a48ce52f580ba0bac3838ef325ea3f8a607cc0f1f353fc638b821705d63fc480b50a382ee085c13f82eb0e0a031c7f7827702b2428a7f7d1b11fdd3c6e53493091fa229a43888fab1e362fa46da514b8e062c2c8a58653006e023c65552d38e2e087c969533d92264cf2843c7030c22421a75dd2551d754266953898f213149a6383848f24d20c8c7724edd8e0e04dc0638ef324aa3b7284cd15f21323bcc95c533d931e473c4a6933c9d831c1c22286b11bfd2fee1768bfb0e2d45b638b80f9042e45b46b781c50386042c7604db19b62434288cc45522313b568fe87030e161b8421483691daa43cc679514995d245246c08ddc9c33406c8978d9c9e6f2ba479b87149ab71c1c2868d5a9d773b740934c85990a343a7c0c7171f02325c5c181c5020e3aea84fcf81192e04245c151358dde1c5c16286f10de644d49998127038a427a90ac05d0e2e3e0490a8e1921e535f6381860d0e0e390c1b38d7d1a4a177c61085e51ab2)))) (q (q (ReplayFast.packedGroup 6 0x479c86892b9208a4bf4987904d04e209cc1328f790d363b049728e71129a300c5e1907b1d3e328c7b6909d1cde1b4c3368a6b24d629fc5c693092322481c6d090bf1f5632e40dc8f3521c62a1c6808d28997b326c38b8d97044a089c6e682eb0e1a1c1c65e827320b6099413987070d6210a40fb8225044e373410b871505d6111434d8bd91b96321c67d8b83024e423469a8b8919aa04247178ec50dc63db4970909ca0b71c1482d92ab1fde40847ba8702a5df0bac9778c3e997b1c5c6cb821f042e1c543838cbd0e1d326e38b8d97044a089c6e682170e2a18c4175870d0e261c1c38886d319361c2c07c92ab0e0a10445fa844504e6099434d909d25ca300c5d18e711eda0d7c715858f1c8d2fd664d871705d6365c11282271b9a1c2c95587070e0a1c4431882170e2a1b4c20880f90e1a1c4c38786b7088a09c413982650dd21a6c84e856917ea361c9728faf1eda1bb43818ba31ce240cc2468e2d0c223dc47584c9b8e2e365c10b87150e221b4c11282271b9a0bac38687070852326c38887171b2e089410b870726821ac4139929499371c1409b80310506031c64d905b20d2495483e8b8720423bec35890b71a1239142508d1b1ac54d0638b8d97042e1c449a087129b2f1c5c175870d1b2e42643828031018e2e949a987130e1a1c5c6cb90990e0a031c09b8e81050600c483e8d0d0e0618340fb82eb0e0e145c1b88f8502ee2f5c82a86b122122f7486b861f0dc2425480591b520013e1638687171b2e426438280c7026e3a04141803120fa343438187130e0e1c3c1c88f84a6a71c2c07c93531f7e35bc0bb8bb7247142666cb870d1432498438b82eb131e2a9c38989130e0e394c69790990e1603e49698d6f15f229fc16a82d126a638fc82387031116183476092a723ce111482291cf209a31d438a8ae71b6e1a6c30f92db145e45bc89690f7193205dc17580c7174a3efc85c4c9991fe434497e8fd11ae2326460e90bf21c63cd46808dc51a9e39345f18e75215a29ac6038a871fe242d2896c98f2132244c38687171b2e1c2c17580f91ade4d4c823888b23ce4a9c82291cf14321c4c969870318ea1c5496d8a2f22de1b8c383861f225a36dc5739261209a38fc53f8af912ca34bc7298aa72556253447f90d125fa3f446b88c99183a42fc8718f351a0237146a78e4d17c639d499c87150c3e1a6c38386b1088a1c0c376860d0b1e1ba43698fc91afa45b45d1533994d6301c5439338a15b1c4c2c790ad24014b6e30f87070d62111437186ed1d8218342a5833125b645c47ee86e91ad231348ae8df898eb05dc38b82eb01f235bc16881f704fe058463a9299231234fc79d81b5019a4a5c846504782ee03e40fb82eb0e0e01746dc814320563ddc7d092b302762edc22a904702ae39fc73e8e4b1f2d4d4e6cb871705d603e46b786e325a61c3438987070e1e4d4c38a856918114d4e383870f0d6e152c304916901f20bac9a99141084a425496e85c71bd630341b68c110e0601740a1902b1f42347480880cf264545b666a92b2a1331c5c3868d970e0e0bac84c80f925a645b46b787150216043465e908d0e1e033c066817719f63d0c82381571715426671e87071ca6365c3868a1924c21c5c175898f154e244c4b191fd0e06223402e91e72132253494691cf209a4b0c22290591c7e2e7438a8ae70d363c4c30f8db723ae2e749658714a3af29ac98491d70c3e1c1c22284290d62356c38986ed0dc2152c5f88ff71ebe1ba433483691aa245ea8ebca2f1fa2301c64c91d7217e438c83a931d17ae23fc8688ca3232244348598bdf1b8a353c7268be31e9e29fc7a38ff11e954c763708e3d0e2e0bac4c789130e0e2be498e8d0125ea371447f8d4f21a239346518be32322327a7f8d2751b412e763868d9720b205dc38386b1088a47f4381805d085207dc38b82eb04fe05841628c7525323d548c48b9d1fe23b145d48d970e0e47f438b82eb0e06017482c870d02ee09fc0fb816123124a648208f591ada070c0e2904719dd2ea65d4827705362f4c7ac8bbb25ca3aac7ec92249eb30b140b0827f02ee03fc0808c8719f63d645c58195032e064c91292e3023e2e9a82cd0c30e0e1ac437087130e1e45a42a58569212a416486187130e0e45a484a870f17e215a435886e10e2e1c3413f81611f464b348098d9d1ea5416638a901325b9365e38b82eb0e1a1c446cb817720b21c1409b8283018e41a413b8efb21fa39cc7b68e670e0a031c386813720d23bec71487130e0e4424851917d0e062f7480d8d9d18ae31e475450a38e0a38a438384290dc24424063813705d647f4381805d21463c5c88c92f51d76495438a902117da4072733c70b01f2399c38291a102b2416a733c7150da61a1c7335059a0b21c5434d87110da61c1c22291fb0e161c346cb81770e2e1c4c84e8f6d1fea03e4389858f05d63bcc8be8f6921ee3cbc38150598e221c5c6cb91fb0e1603e417590a520b20b5c77182c11a0a1c4c388858f25521c3413f81770e2601747288f77204e389c7b68ffca5533f1c381505994321c1c72991fb131e1c4c38687170e22365c38580f905d6429482c88ff19d24aa44898db125fa29a48f5904512ca3884987930914fe111471f8e3924c22a9c57c917f15f21c5c383870d1b2e1ac48fd870b14fe1c4438986e9088a03e44b28e530b1e) (q (ReplayFast.packedGroup 6 0x22344c789131f8e23fc67487070e0a394c70a8e1d23d636c473491cf194e38e42228c530e2e1c545748e3d154e1ac453f8d5b04224a1c4b192b922be43fc95a8a2f170a3ca485f8a191fa235c47d590e326c242d45438e89187246444a68ca2a56b1b842c78609256a3b9c6e891332042169c2d28c9c9ab71c1c38284450d6210a46ad90c30dc21c0c389858f0dda1ba488490a10bfe0d842838d6b218e32447599269063a420477c922d1f9a0ef485b84eb1a2602546bd8c5b1aee0da47694c518e263f1c62887049f8f3f1c5fd87170e2a1c341458c53058a05849828031026e07dc383805d1d0e30bc8d491b10dc210a490a8101190e34c4862912725f63162617c70d18a607dc018813700ba3a1c1b0871717f6412c38987a90e2a0a2c16281610e0e1c3c6179135042240846c78dab18ca3e5494783ad18f53f1e7e3870298a7314c38387050e221c4c98486d3088a1a6c7fa4c538e22314c3858717026e2fec8258fc70e05465684680c323294c263888fc72612314c38281370e2e1c2c07c870317f640aa984c7111f8e4c24629870b131e1c5c381888d00ba45345fd9116a6131c447e3870d26121c3c71f8a2f1b2e1c445348c5314fe2fec3838e531c722ba44b2870b131e1c5c55389130e06223402e9117209e4a9c8f388ff25723c848228db1261e3c9494e8e851f5642fc8719361216a2a1c6038a191fa14c263888fc70e2618246cb871114d2314c53f87a90dda2fec3748707088a394c71c8ae90e2e1c2c07c8965131e2a9c4898703111a01740a19117209e4a9c8f392b3129a23fc95c8f21208a36c49878ca321fe3a1485f8a1926123eac8719361216a2a1c65c919112f225ec8a78de50bfe4a3c1d483ab09f213c476d8fcca29b259438589130e0a23fc95c90d12299314e3888fc717f61c0c4898c53120233a43888db123921c4c2c78c130da61c1409b8e3d131e1c5c383904b12c63ef438687070e26365c60984290dc21c0c02e8c530e0a1c5c09b904b1daa3fdc71f87110da61bb42c792052232313c30f8e79199a1a6430f86e10e0e1ac438886390c863c347fd85431c4933365738a19122624046748db1239233344c791eb251a473c82686991b6e38e45348aa726123cac85f8a7f1f56438c5cd90b5150e301c7e88a2f259a481438390dd0dc210a4358858f0dda44841978dd10a1a3f5a7ded15f1c423ef47e28e1e9fef187c358870f1a723fdc1948f5e9c4b17542ec8e250a1a3eca7ebcfd71d9d331622a8cc518f1304e6098fc70e21304e5fd87130dda244c6298901111a434495387030e0a04dc71e898f0e2e412c4b18c1322be343c7104c13931e244c44691e70e2e314c38281370e06412c94691cf12c64a9c666870d182638fc53f87111c722ba44808a691b2e2a9c87f8e85217e4b1438986ed1a1d4b164a68a7f0e2238e448990d11c7a29a45538ca323224b148148fab21c64d8485a8a87143232e2687c7110e0e3f147de8d0f124e24a4724849d0b1e1b8489986071a8e0d846ca4c1397f629fc38887130b1e38e44898c531202223486891e7254e1c0c02e87050e1a1c541458ae9026e38f45348d97131e1c5c5538707209633344b1928d185e473c1088c131d0a42fc8e9915f2542388494f8f16a3a71c4c38889630e1e363c53f8e391c7a29a44c78aa7253a3eac8719361216a2a1c8e991911daa354c4a68ca2a53f249c7de8fc50bfe0d84068929e985f1b84884870f22d234e4617854b1b3a4454194836f190a4b3a5f3caf915d21c545538713150e2f9c8718f3926c12fce306858f0e0e145c22286b10dc22fcc80d92631c85314e3888c531f8e1c0a629cc530d36104438886d30e26163c3838445194a1c1c3898c530d361c44369858f088a17fc93a91071ffa419c31f9122994b329428390a10bfe49d488390dd20ce0c7495e4c5397f61c5c629904b0e2a1c44389858f00ba336c38687070d62430c8508f4100e601c4878862d20be35d48d2501b8e0e1ac4222901b225e431a629cbfb1b2e314c3868eed0e0e10a438b805d19b6365c386871323623d0438386b1088a318c3168c8723da45aa7a0c71321864284878871106c217fc2838707088a1ac42148d5b0b1e1bb43748d6b218e32447599081063a3be47a090b72502124404a8d7b1d99314e383844522121ac42148d5b18a61c4c6cb87111c321c1c4b1805d1c7a263c76a914922be25347c65149931e244c3898d970e2238648f5928d239e3334383910915f229fc5748e3914d22a9c87f8e85217e1c1c22286b10852356c86187110e26163c71c86ed0dd229a45538507214217fc1b08d6b21e2431c759928f24d20c747a08a2f0d2e2e1495e91489ddb1c1c22286b10852356c37090c30e2a1c5c10887110e26163c37686e921420d848788c530a9218b482f8f0d1dda35d47b682591c4a4cbc74a4c53a1861c44389858f0dda1ba42228507214217fc1b08d6b218e3acc18e8f4118a63f3270cc70708521ac42228e5312264a9c70a888d19d238646d188ff08b245aa79ccd01216a3ce45498a9521523c3c2f6911b25a9311602e91b11889336e3898c510e2143e687c8cda9b2f263c38b870d154e1c4c489870705d628649308d970c62085c1128227043e1c545738dcd15f236dc64d81f7197a1c2c4b280f925564bbc38288ff0e06222c7298d2f254e) (ReplayFast.packedGroup 5 0x42348b58daf178945ae381860d088a1ac48b5862d1b3a0db46b2862f20152e3e5178b8f1d16495c8308a6b0b1e3762708c71718a21c2c07c871518a62fec93e8af9058a29fc3898d970f521c348b48e3f131e244c383930511fe33a43828e531c2a47ac82291cf1e422ba45538703111a384402e81431b72412c7d0914d027643fc50c8bc5050a497c31890df24ba4ac485285a1229631fc7458e4f257e28ba5e2c715058a05840fb8bc517822ebc6984bc58e2a0b145e2909121892f9e50c8a2f22de2be45748715154e1c4c7c6915f24ae3f447458a6b1ae22f9c6d88e89184e443269ccb8f24ad45a662887070e1a314c38593050e0a1c5c38a82c502c203e40fb87130e1e481c8b48d390ad2152c38190b71cc201740a18db923962fec8258fa126624acc74f870f0a9615a43588705088a36bc92f8caf0c624b7274fce9f005201ac86292b119553a7e74f8e9b17822ee46f352dda5624b72982c7170e2a0b140b0871305164c14999c71701f22fec9998dcd1f0131466288ed50e0e365c5fd871321423d9c1c885171eaa1c1462987170e1a1ac430f91fd24ce445c7fc92872126088c6e6909e9dab314c6288f550e0a1c0c38b8d970e26428488bc7070e2601743868031026e07dc358861f17f6445c76a91b1198a45ac91b8157188a43e46438fc69dab10a43708ed51fed3d566288d970e26491c3834fc780922e0c03e807498a3314c38a8c511f8e3d543824fc78e263f1c38384450a2e1ac421486e12186488c7608d0b225e445484a927f24ed31467e3871321423d9a7e3cfc718a61c5c38a82c50e1a05840fb870300ba314438291a1026e00c41458e8717e646c48d48ec91d4a34c486292fb178d2fce3868c530e261c1c5f9871698a31c5438b870d1b2e314c7e38a6b111a1c1c62892cd145e3d4c4c78913254e387472991e711fe434473491cf194e36cc9b38af9042238f46b9915f1c42258c5fd92869ae71c346cb8c531f8e29ac44687070e2631449668a2f1ea6263c48992a71c3a394c8f388ff21a239a48e78ca71b664d9c57c8e3f14fe2ba471e8aa7253a35cc85f8d5723222fec38a871704224a1c4b1894d1945355e38a8d57145e2ba46658c07183a2a1c8718b9b221a48aa9b3c707131e244c9538e5323ce23fc8688e69239e38fc5fd8e53131e4d9c4a68df6a6cf29fc5748715154e4a746b990bf14324d9a7a9cf550e294b36383870d0e2e314c3898569259a3d4c8428d9c9ea71ad438a81611ea5314638387130e1a314c38b8bf38e1e1ad42b4871502c245a49668d9d1ea735d47a94fc78e263f1c3828bf30e1a314471f87131b2e1ea45fd870300ba))) (q (q (ReplayFast.packedGroup 4 0x371a5c1c04917062ff403a51a1a48e1c148d09332a60b263c62889130e0e1c346cb8c530e164c1447f8ce90e0a394c70a91eb208a473c79087170e2a03e44b2871322d238fc5fd86e90dda1ea493e8a7f1c22286482692b91726319c8549187129a286438386b1088a37fc57c891319d2394c70a8ae9154e1c4c7c6915f25863ca485f8be722e60cc46fc8fdd22863cd478792d51c9a38c468090e31f564a746b88a6b1c2e36c48ec52b9931e314448987070e1a365c629870b260a23fc67487051ca638548f59045239e3c84389871701f21c545fd8e111432413493e8af914fe45a471f8ae912ca2a9c95c898f18a2244c383870d1b2e314c385930511fe33a43828e531c2a47ac82291cf1e421c4c38b80f90e2a2fec3d482c51c222864826860d24fa2be453f91691c7e2ba44b281f7154e01746dc904b1f423ddc09d8bc5129a497c7c6863121be49746b790a50b422edc87682031dd207940e58ef714d628bc69c52b991164ae48a68b8f0c1a1ea437686e917f61c1c35884450e2e1c54162816103ee152c8b9833103763f749188631043a37f46ba8e7f1d3605e46988e4b19f601248068de11d4e4cc477b52318e0e0cc43d491730a961ac42228dff0c1a2fec38a82c524624ac42d081c520de3eec8038c2918b633541e083c52496) (ReplayFast.packedGroup 3 0x412c381888b1432481c95391e721a2498482291cf209a313c3838bfb260a365c38986e9248e1c146298c510e161bb450c870d24c2263c4898717026e412c44591e7254e41148e7904d0e06481c71f890121a218343d491a115ce187c6db86b101f22a9c22a8453089e3de4342908d212a018487b8063230633548c98af9236a39bc2d48a6b22e628bc8b7902924223f4497e892908de4172737c7030c1a39bc791866b0cd23f948d34c4f989e39e4917923702ae46540a28b8300c2018c0918dcd232641948298af917623cf44a68f051f1a29fc53591d51cb12e0e3818031026e07dc5c18c96a2e71c0c8b983311882)) (q (ReplayFast.packedGroup 1 0x4c1698286f10e254c16982871718a21c2c07c89650e1a314c0fb8d97131e2a9c38989130e0e1ac4923861f0e0a240409b8031174a46845fd86e90dda) (ReplayFast.packedGroup 0 0xe124ca498286ef0e25))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000801000000000002000000000000000044000000810400000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000801000000000002000000000000000044000000810400000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000801000000000002000000000000000044000000810400000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [46, 52, 59, 86, 90, 157, 204, 215, 231, 235, 251] 0x800088000801000000000002000000000000000044000000810400000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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

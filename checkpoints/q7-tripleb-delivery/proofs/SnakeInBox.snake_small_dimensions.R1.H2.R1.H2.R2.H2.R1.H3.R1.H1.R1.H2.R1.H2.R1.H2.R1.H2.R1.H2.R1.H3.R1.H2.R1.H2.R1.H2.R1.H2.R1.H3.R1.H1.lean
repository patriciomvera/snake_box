import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da394568a5)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12789e)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12f82e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1da1b435865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb5d64234)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xeedd63aa)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd55a3246)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c62cc51883) (leaf 0x153876))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10960b414)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2582b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe7dc8250)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcdd94242)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d88a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x85)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d8aa)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10e615428)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc5d8b3)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x128820)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d432855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc778bf)) (.fork (leaf 0x13a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c828)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de39c678af)) (.fork (leaf 0x1021f43a85d) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x11518f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeb5cf252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd1d9c244)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xda19416825)) (.fork (leaf 0x1822844e821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105e04262)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6a054)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfadee25c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11161b268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfedf63ea)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x10213d) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12e25449883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf0dda256)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e43a839) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x124818)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10a60d418)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3945a875)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe95cb252)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x105147) (leaf 0x122814)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x103e003fe)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437869) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc0d7a2f2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5702e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10615d) (leaf 0xf8dea25a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x20220438841) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x110619268)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be35c678c7)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbcd722e2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e460881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf4de2258)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021f42e83d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b452825) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1181df)) (.fork (leaf 0xe21b43582d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11a804)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee19c2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629451883) (leaf 0x152874))) (.fork (.fork (leaf 0xd219431845) (leaf 0x107607262)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc4581300)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x15224444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c578a7)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623445883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe24e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfe5f525e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce39471863)) (.fork (leaf 0xda1ac2682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110a1f)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12b8a6)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1021e43a869) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd5da4346)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac2582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x129822)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc33857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea39462865)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x87)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf7de825a)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63d479873)) (.fork (leaf 0x2022043e841) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1348b8)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da394668c5)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe5dc4250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x130830)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca38c628a5)) (.fork (leaf 0xde1ac3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43685d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106605262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc357f2fc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x73066)) (.fork (leaf 0x1422644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c268)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x105145) (leaf 0x120810)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf1ddc256)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd7da8248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e41a)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea5cd252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0xee1cc33857) (leaf 0x140850))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e80c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x5d03a)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10c15d) (leaf 0x12e82c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f63dc79873)) (.fork (leaf 0x14622c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12681c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x110e1a268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646a899)) (.fork (leaf 0xde1b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x108175) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbdd742e6)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x20238460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf5de4258)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14426)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4d62234)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd45a1246)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x108e0a264)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11f80e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf225c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe0dba24c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2ec4e89b)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d439865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc6d8623e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12f8ae)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb6565234)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10f1fb)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12b826)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x141852))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd5da4246)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x109e0c264)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc838e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xce595242)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da39452865)) (.fork (leaf 0xde19c2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbf57723a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7)) (.fork (leaf 0x16a2744a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf75e725a)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x2022043f841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x134838)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba354668c5)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1288a0)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19222424809)) (.fork (leaf 0x1422744a81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1005f93f0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ea394718c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c8a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021f43a83d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11718f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a824)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c336)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04406)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f23c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x72064)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef25c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11161b434)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec578ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623c45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x102145) (leaf 0xc8589310)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x18620c21803)) (.fork (leaf 0x1422744d88d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xff5f725e)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e639471863)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10813d) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13625449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf15db256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e42c839) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x124898)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe9dcc252)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x107147) (leaf 0x122894)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x131832)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc157b2f4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x5b036)) (.fork (leaf 0x117197) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10915d) (leaf 0xf95eb25a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x12622c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x110619430)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678c7)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c728c9)) (.fork (leaf 0x102175) (leaf 0x13666527e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbd5732e4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf55e3258)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10de14266)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1b435865) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4561234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613425843) (leaf 0x123896)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x132834)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c71867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x610a212422843084)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfc5f13e0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0x19224444809) (leaf 0x144858))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc758730c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfedf625e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x11b806)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1181ed)) (.fork (leaf 0x1021e43a859) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10a60d264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xd618c2582b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1298a2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101147) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x103e00260)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca31452865)) (.fork (leaf 0x108a0f) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc05792f0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5602c)) (.fork (leaf 0x1ae2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10215d) (leaf 0xf85e925a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043c841) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xee1cc33863)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10fe18268)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8c5)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5250)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1de1bc35867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbc5712e0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf45e1258)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021f43683d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x116a2b)) (.fork (leaf 0xe21b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde19c17827)) (.fork (leaf 0x15629451883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x106e06262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc3d802fe)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc69873)) (.fork (leaf 0x13224444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c436)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ea1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3382f) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf25dd256)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x102a03) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11018f) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeadce252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a472869)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd159b244)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105603262)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61d439833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11e88c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x6704e)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12e8ac)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x110e1a432)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3184b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1a233c668cb)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c738c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11d80a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12d82a)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10e615266)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c728e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb5563234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d53a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3945686d)) (.fork (leaf 0x106a0b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62ac51883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11f88e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe0dba372)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f367c18acc9f973e3c5584f899f122a827e4cf89153d3e2e7c58a929eff3e2c5484f9395063e4c7bf8a749f8f3e4c5384fc592ca14b27e1c96305493f064af82869f7f257c09a4fbd92c6013a7ddc9190ac21a7a7dcc975126a1cf44444fb7812a3ed61c180f09f670ae42194fb186f60d127d7c357068d3eb64b4865313ea19427d5c96908a6117c4ba8fa98bc219427d3c6570ba218aa7d2c72311361d527d1cc5918b63e8639f82a112dd3e7e61d8f5f18793e7659985d916693e6e0dd89689c3b03c470e80f69d7b01e40394f7b9552158c5554f75964a3d745934f7796862d147c2cf850bca25ac0a789749f0b25a40a6896a9f032ccc4d98b349efb2d7c5b08f7982e605fc4b3860112d13e1e5a88f6516a53e362c380c312d93e665898b11135e2bb27cbcf9716022c3a7cbcf971f323e0c56a8f91158e3e3455b8f89154e3e1c7bc8f7d1f023e147bb8f751bf237dc51b4f759eea29127bbcf7714a53e167c28a5c9f033e045354f7d9efa29ea7bccf7915153e1e7c38a989f333e0c7c88f8f1f123e2c5748aeb15ae2b645698ac3158a2ae45598aa115263e647bf8f7b14e629d45378a631d7a29827ccca8301de29f27cbcf831f223e3c57e8aff15da3e545728ad3158a2ac4554899d15553e565768ad713562b627c9cf9314be3d645304f939ef6298a7c1cac91ec62b2a7c8cf8f1f1a2ad27c7cf8f1f223e0c7bf8f7b150a2a1c53f8a7314ea29bc5318ebb14c13e467c58a949f1f3e245514f8d9f1a3e2c7c38a969f1b3e245524f8b951a3d845474f8995363d6c54e4f879ef23e0c5444f799efa3de453c4f7d9f023df45344f819f0a3e0452d4f859f0a3e1c6fb8df514693e1e7ba8a429f0b3ddc5284f839ef23dfc53b4f799efa3de45334f7d9f023df452c4f819f023e0c6fa8df314653e0e7ba8a409f033ddc5274f7f9ef23dec5324f799efa3de452b4f7d9efa3dfc6f98df114613dfe7ba8a3e9efb3ddc5264f7b9ef229547bd8f7d1bde37b45164f7d9eea28ea7bdcf7714913de67bc8f7b1be237bc5174f7b9eea28f27bcca4b1eef258c5234f7592be28e27b9c00913de002a7b8c00913da002a7b7c00913d6002a7b6c00913d2002a7b5c00913be002a7b4c0091396002a7b3c0051326001a7b2c0051322001a7b1c005131e001a7b0c005131a001a7afc0011316000a7aec0011312000a7adc001130e000a7acc001130a000a7abc96512c225fa7aac96312be25f27a9c96112ca25ea7a8c95f12c625e27a7c00b12ba00227a6c00b12b600227a5c00b12b200227a4c00b12ae00227a3c00b12aa00227a2c95100153d0e4a7800a9e8325340054f3f9296002a79ec94700153cee49c800a9e73236c0054f3791b2002a79ac83b00153cce3a980069e631d440034f2f8e9e001a796c74d000d3cae3a580069e531d240034f278e8e001a792c745000d3c8e3a180069e431d040034f1f8e26000a78ec71100053c6e38780029e331c340014f178e16000a78ac70700153c4e382800a9e2317e40034f0f8bee001a786c5f5000d3c2e2f980069e1317c40034f078bde001a782c5ed000d3c0e2f580069e0317a40034eff8bce001a77ec5c100053bee2df80029df316f40014ef78b76000a77ac5b900053bce2db80029de316d40014eef8afe001a776c57d000d3bae2bd80069dd315e40034ee78aee001a772c575000d3b8e2b980069dc315c40034edf8ade001a76ec56d000d3b6e2a680029db3152c0014ed78a92000a76ac545000d3b4e2a180069da315040034ecf8a7e001a766c53d000d3b2e29d80069d9314e40034ec78a6e001a762c535000d3b0e28580029d8314240014ebf8a0e000a75ec50500053aee28180029d73001c28080049d6f001c27f80049d6b001c27e80049d67001c27d80049d63001c27c80049d5f001c27b80049d5b000c27a80009d57000c27980009d53000c27880009d4f000c27780009d4b000c27680009d47000c27580009d430024274800a9d3f0024273800a9d3b0024272800a9d370024271800a9d330024270800a9d2f13740044e9589b20022749c4d700113a4626a80089d1f134c0044e8d89a20022745c4cb00113a2626480089d0f131c0044e85898a0022741c4c300113a0626080089cff11a40044e7d8722002273dc38f001139e61c680089cef0e2c0044e7585660012739c2b1000939c615780049cdf0ab40024e6d84f20002735c277000139a613a80009ccf09c40044e6584de0022731c26d0011398613580089cbf057c0024e5d82ba001272dc15b000939660ac80049caf055c0024e5582aa0012729c153000939460a880049c9f048c0004e4d82420002725c11f0001392608e80009c8f046c0004e4582320002721c0a70009390605280049c7f028c0024e3d8142001271dc09f000938e604e80049c6f026c0024e3581320012719c071000138c603780009c5f01b40004e2d80d60002715c069000138a603280049c4f018c0024e2580c20012711c05f0009388602e80049c3f016c0024e1d80b2001270dc0570009386601480009c2f009c0004e15804a0002709c023000138460028021000d383e002801f000d3836002801d000d382e002801b000d38260028019000d381e00080170005381600080150005380e0008013000538060008011000537fe000800f000537f6000800d0005) (q (ReplayFast.packedGroup 6 0x32b46578ca113b2325a8c4c52112be00e2728c969037639440df51879ec63d528c2c297058e09ea8c1c5e10c9d4606390877ea2ff3d7c15d827f04f545f62ad869ea2f7175c34d51799152224a8bbcd75082635da8bac9710abe20848b551738f66155c2a751719f0a025c101516f92321a5a8b6c9690c9a458476a8f56a2d725c48b28a230f9945a64b9886f142e21c28b3d15f0d4641828b2c7c512e1458e0f68980a2c325a48928f010c99457e35386ab204945760468f54a2b72f8c3578be4a2b333ec67e90cd103e25c28abc97711fe288c4835155841a25aa7d9c4531f65454e246892912e5454623d8976a29f0c54738831aa29b0a7c1fa514b8c4e259a7bccf790c0e25b28a4c44502da10aa8a3c149040545164b4896f0f1a2214325511ba236012c4b4514392e610fc1ce83cea283101c2048f54a27f0ed41d98f50a27b10e42218980a2771e9c3d48f56a2731f1c4b8513789160e6c240513590d625ca899c5ab0b5a260a898c89d1132225c44d8f570b4a44be2d38982a25b35d444f8d76a257206c4108f56a2531254142886507a1449e098905ca24b19244b4512392e6102409883d2a24310c44eb842aa23f25cc204813107a944764ba8295080e0ffc4db83f8a2370134295896e9fff3ffc21551199ffe10a288bcbe3043a2f9288ac5b10b66260a889c5570b31444633b86731305443e33a867b130542de4b4896f216e117484682dd037639bc7288f54a21b25b430186890da9442e49a8975207e25aa884d0271111441e8578892a20b370425e8dc2a10b36e46dd9085123625c2881d0251eae1c5c3be51018dde1b5287fc81110163d5a81ac969206a118487ec9b5038143ee4ba8733213643e645088a5130543de83488fea1eb40943bc507f85be25ba70bcb9b176138567118e151c26385c1bd80f8a14b429483f50f38ac225c2878c96d0bfa1b72877c3a708a610a2876c7cf12e143ae39e88d120ad42b61ca90aca1d30e9c873c455085143967758ee70b2d438e117896ca1c3105c4c050df92d2419c4db9032a1bb223450d8890a13342644b3506b9dee41aa86dc60321b317342e150d78852278421650a388a6428a7d5c45d1f5543566d18f6d1b49434e4e3822ea1a325b412a906ca19f0e6c23f50cd99f60cac67e50cb9aea35dc45488ab1ead43267ab90c78e421f3a862c99f01e9430e4818a111211385e70a8e1713420d12860cccf19c542fe69c8f6b1a7542d66e290b4a17b1c9c4b950bb874e11da85cc39b08f1425e84b9077215541fe83b907ea13b119c155507fa0fa41fc84e909b212e3d5a85bc96f08ba0b7a83cd0791b9d42d683c8dcca12342444b850b39132225c4c150b18bf6178c81d50af926224b44c150ad891611fa855c88f12e942a67968f310ee9429e7908f230ee9428614290a0a14b1e2c3c18778a1470e4c21450a18e5625ca84fc9670c4e3c1c3125097a12e259a84dd09b12e942764ba87331e5a426e4458a2b111d3cae7748f2aa1333c3478486229e573cac7ab5077a0ee259a84bcf0f1e16188a7e0c9cd12e61cac7e05095905e0d1a795cf2b1e5e1dd2849c67d0b85424618589cd06193cae7748f2aa11f3d5c81287570e2e1dea846c96908ba40ca845c6590cba260a844cd75081635da843c9670c6a18f431350859b7212546dd508391ae10a2840c79713ea1e5283fc7810f0a1de283ec777143e1dd283dc80d130541e66e48f6f1b9541de77f8f010c4541d634586891ea541a63db9068a0e71b5c50886dca0e31e7445b8778a0df102c82e506d92da07cc827506b9de21892834c7b51ea5419e0e28968a0cb22ec4618973073610aa831ceeb1e123d5a830c79b0f3a260a7d0cfa112e9417e4b38625140e188a82ec3d3139a0f5282dc82f068d3cae7958f56a0b32f8c1098be4a0af25bc3c78a1f0f194156393891510d5414e118896ca03340644b8505192ea409c7dc504f845a25b2826c3fb13a20ff278dcf1b1ea5412e7b784cca0930e6c1d08fb912ed411e3ab871b0eed41164b78f57204a1cc43ca504380f615944b8504192e60f3c1eb8e5b080e3d5281fc969029611547cd50158586405281ec9670a36196c316503b9eba1a142e585c2a07325a42f18648a05f40bc384503786520c947aa503591a2234c819c1bf12d140c63cd879d0d2a1a74489890d130640be351902d8d424092815c79114361e52814c919123a0c1a813c84d109e3d4a812c79f0f323d5a811c96d03f606141165021926a25da78fcf1f1ea62144427884312ee25cc2458478a03f0e54240501d874e406e2578476a02f1ff480b50199ff61f2c80bc8011ead405615e8f50a02725ac2579011811e080a807c5e3109e170a806c9690ca62814326500b81fa03fc7aa500992d612c40498202a00f24ac48c847ca00b12c423b50038f561ebc7a9500192d608344dc82089fff0e8442589729ffb1e4c4b74ffb92e21f1c79587ca9ff3123c34a4faf857e3eba7fbcdeb1bf53e7e7cf8c469feb3e7c6224ff39f3e310a7f8cf9f18813fbe7cf8c3e9f0f3e1c5ae4fed9f0e2d6a7f5cf8716b13fa67c38b569fcf3e1c5aa4f779eee2d3a7f2cf7716993f8e7bb8b4a9fc33ddc5a44fdf9eee2d1a7bacf7516613f767ba8b2e9fb73dd45964fd99eea2caa7ebcf7516513f567cb8b209fa73e0c5694fd19f062b427e7cf83159d) (ReplayFast.packedGroup 6 0x3f6c59d8fe29fd346745b3518fa31e3fa47f08fd91671463e8ce8b649f9b3f348c78f7b1f923dfc7e391a8a5cf0eb44ba83a1108a25ca972cd992386366a971c8490b9e1a1492452e192de40947ab877d1e423ff2817cf69205d40d64689034a5bf3d740bd81450249472667d8cfd22b247228bcc9750e6645e28f0c35b23c14b761ad8971122a478296dcf5b0aa6153a8c1c9690cae460a96cc381069546167af9184a5af3d741cc812b02494b567ad80a9011e01ca8b9cf5b22e5433e4bb848b219d4b4e06081ef04ae061411b50d99eba4362898cf5b012601ca893c9730812449a899c897113244cc89852d19eb601e403952cf9eba05e40a38124a227160c88950eba1d625ba824c39320913e9e7d38966a59b25ac1f683f104054b2e7ca86fe9f4b3d9c7d2500f9eba403a80ed01d12ed4b2618d89d106394b1e7128e1f01f54b1618f89a106314b0e2cd89f90b414b0634e89fb0d354afe23f8976a0d741ac4b350c5a18a03e282ed05d12e542c642790b0a10342044b75073a0e625b295ec64d12d14aee3298968a57311dc4bb52b788fe25da95ac3f512e94ace7b48708a563193c4b452af8ca225a2956c62d12cd4aae1838970a5533d7c38a52a79eda2372952c86d12e54a8e4458974a543224c4ba529f911a25d294ecf6f12754a6e7b38754a53322244ba5297912225d294ac78d12dd3dc67b884daa5271b644b652918daa25b2947cf630b014a363e68970a5171f244b852899ebe09ea943c09712ca15a2942c7cb12e14a0e7b085469ed73dac41e502ba05625ba940c79712dd49fe3ca896ea4fb1e3c4b7527b8f2225ba93cc3cf12e549de7ae8124a4eb0c244b85273861e25c2938c30d12e149be7ad8072a4db3d64015526b838225a2934c3d712e5499e1e68972a4cb0f4c4b9526387a225ca930c3d512e5497e1fb8974a4bb0ffc4ba525b87fa25d292cc3fb12e9495e7b6846aa4ab06f44b452538352259a928c1a312cd493e7b08066a49b06944b3524b834e259a924cf5d0b85491e103896aa48b08244b55243840a25aa920cf6904e548fe105896aa47b21bc4b9523b90e225ca91cc62912cd48de3118966a46b18ac4b352338c4a259a918c87312e548be7b88948a45b0b8c4b7522b85ba25ba914c90312ed489e48389769ee73dcc4a9522591fe25da911c6db12d948864348972a43f24244bb521d920a25da90dc90112ed486623c8976a42f08cc4b65215846a25b2909cf5b0a9d484636e896ca41f1b5c4b6520d8da625b28c4cf7309bd384e7098e1b231146b64b988bb125244d27c4c0350a46259a7edcfdb1f122c6c7cc8b1d16022c1457891ad15ae3e3456c4f8996023e22905c257046d482667d90ff19f9481e4b686d514161b62886c96d0dde4432902c1a112cd480e16382cf1ea145364ba84b912ea052c8a65201817e02ec7a851ff8dd215842ce51fd86c20d228fdc96902f605147cd51f992d204fc0e49066a3ef098402280f0a3eb2e5432f8b96a0ab41544b951f3873e3d428f8cf7309bd47be7ac87590a5214328f6c9690cae3ea28f5c815103a260a8d4d1a915013e267c48b08a10b42146df51e9a10a36f27bdcf7b1559463e8c78abca3cf25ac04a8261233547964b8872710561f1a8f1c64b12d147864b8836123bf1c9c3e751dd995a0b9c65751db887e470c1c98430a3b333ec4018cfca3af14843be51d59c3a3d528e9c66d03d63d5c8e8cf671ea9473e6108f95183d47365f98bcf17ad472e65687a1195d472640b8982a38f0d144d4834ea38b1b9c36a51c388be25bc469845712e947060a583fca37f0eac22a91b4a30340948c08f56a37b030411b51bb838625a28dcc913121a260a8dbc34b13a60d128dac43113aa10a28d9c7ff0ff6260a8d8c7ad2037406c4bb51af92d6025425c919a9f270d4c1b8834e9fab11740b384349f2b3e5413386fd12d13e5612f896c9f0707f40fd8f509f230cfc40189709f1f0b844b7514d88c645327cbcf590a193f4634e8a030d313f4e48b8f758b9e1a52736ce4f1cda3d427bbc0f5134203ea7c3c327064626027c0ccad05da32ba8d5d1ab1f023e1c7bb8fdd16823dd47e98fd11f2e3e3c7c88f8316422c8c7ca8fd515b22c4c2c48aaa9fab2ac45628fd515ae2c440758ab89fab2b4c5608ad115ce2be45808b0a9fa33f445708fd51f322bd27e9cfd51f323f4c57c8b0d1f2e2c8a7c0d19d16d546ae5bf8b7d23562db47c08b6ea3573f7459e8fe51fda3e2e8ce8b689fbb3f747c58f89161a46ac7e98afa9f172c7c7c48b0116113e268d58af715ea3e548d6cfcf15b946ae7e78fd115c53f3e7e791ab235a3e247c591a91f2546b67bd8aaea357463c55f51a994fa446c53f51a7985a3da461751a598ce3d9c63451a398ea468c63a82cd18ed468e4b7875b18ed468669783871a59467e8cf89731b2222f46c7519f9b1e11046c85085a10a36ec4948db8a10b25cc8428dbb22a636e2842d08512ed3f2e6ed8f711bb93df66f18f731bc93f4e7e88ae71fa6463c7c88ac29fa33f447be8f7b1f953df68c78ac0a33b2d7c8ce8b5f1efa25b43038b60a33b259c0bb8b609f47316c7d18975054631628cdc20312d546664b983932081465e48b91958bae1a528c9c1410392070a8c8c969039a00fc819518f9572025c55d518d96222c4c2d785a91ead462e6538cbb197a))) (q (ReplayFast.packedGroup 6 0x5c49f8c43f22414fbe4b88727124e44e29f6c51d11761dda9f5c8290a3a4fa62b086f50b314f9e0be8428a7cb156434b53e382fa4f8622e8428a35b25cc39385d723594f7e8f393db27bb3e1494c53db92d612e40a591e6a7b3030412b80f0a6d324ac9b48970a7af3b4c767859aa7ab1a54773869aa7a725cc9c4939ca74740ac9d153d192e2249c8f253cf8dce43c29e6d2b9096225aa9e5c0b3016a3d429e4c6e7274e1b7a9e3d1c308594f168e1845d25294f0e4b9923b27123b2c7689236a783491c4da9244a77f07e40fb9362a77b12b425d9224a4a7259c92889b124a54eee4b88283064a49ca873c16721cd4ee69068a0925254ede2898f96a76b182c3048f52a7674e144b493b18c1a10aa9d7c16d1ea14eb638c872d25514eae1bd80af06a1437686e8974a7534a5493d8f2322d94e9e30286031ea54e9628a8f96a74725d40a584b9229a49fc93d82a308ca4ad29b7d20126dd4e864b989270e4e4a9286cc60321b14e7e7ab90250e664a029cec973246248ec39185d51ead4e6e91d8f2d22694e6642088431ea54e5e38e92a8a72b25c42af86991dde4a129c9c17d02ce259c3738f7924214e4621e9384a71f02dc9b54e5d9cba49829c6c1d303b240da9c5c1ef25bd4e2644d889d1ead4e1e0be816712ce3de4880503392d648fc4d19154a1fb25a487e9032a70b10ac4e08432a3e70e748f95383849e098c4c05381853a4a22856d0ad12ed4dfe4bb84b125724df60fc81f71ea14dee1409288a6f307240e69036a6ef051493b537587620ebc7a85373839207347aa537181824dbe1bd8350a6db122c240536b84aa08f40b18236a6d324a424a8972a6cf00bc0c0926ca6cb0d8c4158970a6c70b441698f50a6c3211c4248f52a6bf211c9aec73725514d6e6848d0b219a4d666778cd119b54d5e4b685fd0dce488a7d9c43d07263eca9aac975080a129492e535392ea12e40a492b4a6a335546b5519d9aaa359a7bdcd491a4a3dea975cd011a25468e8d18cf0a5db335c67852ef99ae33aa979ccb3198d3fbe6438c9ca34b321c65151a7a34e46927f5cbe917fd3fc65f48c049f472efc5e951cf977e2f627ebcfd717613f9e7f38b8ca5eb2dcc5c652f79fce2e1a97ecb73170d4bee97d92fd1a294bee97c92fb1a054be68d192f919d9468e8d192f719b1468e8d192f51991468e8d191cf1969468e8d18fa3193d468e8d18ff11fd63fbc62851a3a34632227f8d2f11fe24bcc60b52f1a5d24bc460052e9a5d24bbc5f552e9a5d24bb45ea52e9a5d24bac5e052e99fae4ba45d94fd79fbe3f5c5ce4fdf9fce3f7c5c44ebd9eb63af27f3cfe7233a2dd28e2c17d12da059c0c191c512cd4d3e1c38834a69b3d6c058807903e201ca8e9c66503c6474a849c60910863d742f185cf2125436e7ae88490d12436a9a5c7030ad54d263818532a68f20dc2985345928a14ba9a1c26901014d061c4836aa67f0e2402a533d88ce0a3a99dc4bf05514ce625f828ca66f133c24d5335899e0d9a999c4cf05154cc62678248a10b133c09b4fcb899e045a8cfc4cf00fd3f3e267803a9fbb3f747e7518f9fba2c148c7919f16313f9e7ee8fe71f962c1a86ad0d521094c0686a9300a3434684980532f9ae6360a996cd711b054cae6b98d80a65335c46c053279a9e3582992cd4f1abd4c8e68e8f7ea64333e4687531f99ee343a98eccf91a194c6e67b8d0ca633333c6725317995232fa98accab197d4c4e6558cc0a6233f646494f9f98163e7a987cc0d1f3d4c365ef8bf4a6172f845fb530997722f2a8d5d1ab17514c1e8d58ba69f9f2c147f34fdd9fba3f3c56f4fdd95b62bca7fbcdd31fed3f6e6e88ff69fcb374c6eb4fed9ba2375a982d30517213e2e9828b8ea3574c148d58b929fd33fa45bb5305a60a3e2c7f68fe51fb63f7459f53059fd22dea981cfe916f13fde6ea8ff6a0f3371c83c50859b6e4212980cdb5210947a66d991e8a5ff36c48f450d59b1a43528d0cd8b21a946a66c491a89f8f361c7e34f7f9a563dfa7e4cd291f9142fe69390bf234234ca85fd0bf1a7d4bf667f92fb99d24be666a92f7998a4bd665891cf99363e8e8d18c849fb3315c7ec4fe198aa3f827f1cc531fc546966278feaa3473fbc8d191a5189a3e8c62e51a5a34a31aa8d1d1a318f13e7e60e8f9e9feb306c7fa4ff398323fca8d3cc151fe13fbe9798fef234e304c8e78c22a34f469c61852f397fa4bc65f392ef97a24bb65de92eb975e4ba65cc8fd7970a3f7e8ce8b709fcf2c5c8c7519da33e46747f38fdf166e2c547eb519da33a2d8a8cfcb031f972b6c5774fcd94de3f327beca6d1f993fde7fb8f7d1f9637827becf7d1bd13fde7fb919f1f96377a8cfcf7d1bcd435686a8da1233e365a86ad0d51b5546a68d48d9f233e36528d4d0d51b513f1e7e38d9d233e364a7e3d0d51b4d3dfe7bf91a11a6d3dfe85f8d429f933f248d08d349f9342fc6a04f7b9ef646846984f7ba17e34f27eccfd91ef63e8c6324f7ba34a31ca7ecd1a319013f867f08fd91f46318a7ecd1a518e13f868d18c7e9fc73f8c7f08fa318c13f868d28c6e9fc7468c63e4feb9fd63f8c7d18c5e9fc746946364feba34631ea7cfcf9f1fd6473c6154feba34e30e27facff51fd6473c6144feba34e30da7f9cff31fd6473c6134feba34e30d27f8cff11fd6473c6124feba34e30ca7f4cfe91fd6) (q (ReplayFast.packedGroup 6 0x555604a8314aaa7481472b9250aaa304040818980aa9f39d47aa50b992ee122c85c554d82de4812aa5cf95247d55267b28f56aa8f03047c69210aa8b08ac2c39210aa874d849cb541b904a20b44c14f9d92e22464a615491a142539c95452e592de232c3ce9454a98325c4a60928aa82350449729490a82325cc9728d6f265e5404a0854e3a5ca538c7ce8cbd199a32dca0d4fe99efa2e0c4b4896716de51d47f48b8b173d55069729410a647538c9914f7b9f3a538c7bd4fc7a5ca3f1a85fd4e3217d4c0e7be9302a34f511c8d34fe3a88e3f8a974cf7d1f9a4ba46024fe1a88e3f82988d44726213e2e7be8f8aaa7f3df47f44fe79f9a3df47f353059efa4c1297ccfcd288e3df497c52f79f9a3df497b52f19efa3f34978553d9f9a3df49748bfe9faf3df47e68fd69fbf3df47e68fde9fbb3df47e68fdca6134c1c98451a39efa511c7e691a2a3434b948d050d5a5ca4352980d2e5260146a697291a8a64f3e7499353259f3a4c927e4d4e31f913dfea718d1f1efd54ee7ce8d4aaa733e746a655378b0616147a95535905a48ba850c729214225c2a99c4b508a20dfc1329188aa63052493b552f9ea20a7418a552d829648faa95cf7902e2259aa94c9711ea6546438d9138aa4f06140c38f50aa4b47345dd8bc2aa471ab43548f56aa430ddc1a2551f92ea3d5c9c487332155547646984289f430a8c7d054618e725182a8dd28b14264a12a8cc7b10f663d4aa8bc455028e3e6aa4fc915293d545605780f6aa2749544e09066a12325c481b9090aa2311740c08428aa1f0cbc19b8980aa1b0aec1608f50aa170d6c1a5550992e2334c8669480aa0f25ac25c814b248554169c4883f21b9540e41f9389247548564b6817d04aa4852a80cd7d1afe44b46b28d68a9ff1bd491954fd9aea534c6bb54fb9f9a3df47ef8e171fae47d45c154f9888a05c4a7bc42b13ca10b2a7ac44502ce10baa79c14b237553c664c896f197632f4a77d1dd1942320c64554ed972a51d433a8966a9d74b946b7948f265e4c048d494e9a0f24bfc85a94e0a9cf1d5c3ac8f52a357227c2088974a9bf0afc1ae8346a9cb0e1c1a253079efa4c1ca728b812892537c8d554e59f1646aaa24d47516d93e766a292e71a8d3df65998f7d16662cd47ce813312cd3df64b985db16693f367e685211ef9511ea23944912e1538e691882f1a4153866ec8ff6a9bf3fa498253f5a7ea25c2a6ed1f516dd536e47d88ef2531536605b9420a9af25c42af882122c953564bb84ad2159534e45988b11ead39de73c8e77063553464b78ffd22c24092a67c295064a4b12a66c7170e5e4aa2793cf27252d532e38e9134a87f50fc4b854c9805a49b2a63c9731eae4e743918f310efd49c62b1856124e153164fb859aa98725c43948561227153064fc90eca97f158c2b09090a97b25cc7588eb50baa4e74788869aa977115421a54b98efa1dfc29094b5240952de39e8894a96b22f4a5a505f92ce22ec2eb905ea96b11044b954b3850252c2794c7791e521dda784c6951e121a62a01c6f5280552c614c9288a95f4504826542d810e50b2793cf27253152b625094ab89061202a54c171294f10fc21554a58592528e1bb91c6a83f4094a0f8f56a87b4094a1e541b99963384679941aa94340947ab87230efd527e41f9228a87750ec3bf527ba38649eaa29c79f28a552761748f54a93712bc240549992ce195c2e88fa713e64ab2a4bc437130150a64b682552851525648c8698a927195c7ab54919ade4cbca08948f9afa35fc8448d631ad152366b48d78a9172e540ee8b96a91325d40a084092099521e8fa8b8325f95216a07904b8922412aa41c4931ee1520666d947f99de34128c7c69713fe1a627ccd02525013f767ee8f99231d51f66458ca0a8f72e543388b96a8f31bd47dd54779aea22cc6bb5475972a07445cb547399f60cec67e54719aae35a2a37c09501e151b64b8872912be0a22a35cfed1fb551a65ca866d172d519e1bd946581f2453c805512b99f644ac67e4ee79dde3b9c9425463a1da3ba489c54618e364aa2a2fc2cb058a3d42a2ec1ef03e23d42a2dc10525055166a298967087e25cc39388bd27ed515e42a8694a8ab25bc93d8a191ff9514e28d88c3280d51462e58f52a89f3c0c788909aa89b2e543328b96a89700fc92a544998924284625544798921ca4625540f880a503aa22c72710e9510e120823b130151062e29248a8374c849ad93231a324c947e4941aa87f1c843bf8f2f21d950f67ab91810e4250ee4f9877ca873206c8635437a4923d4aa1acf0b0d3550ce7bc8966a863096c078542f99e63422a16c07524dd4f8e16493e2a85725b412d942982fa413aa13c4530865509614d9288a0db095c8364e7f9cfe2602a11c96f204a3d5c3989280a8430d6c1a3541f8e461dea766d2331d9a48d2a0ec9ff2295506e9948d4d282250666ad94179ada35f2a0ac37d238d504e7c88f54a82346848d4907925fe3fb485a8fdaa81f100c4c05401a80225d2a06c5fb0bfe3d4aa05cbc317ad502633c9236a80f1de4509877aa80b156490953e788aa4f9aa01c5d10d295006201844f24b54ffe28c877927ae3b4c4fb859ea7fb155490953fba26a3c2c91853f992da413c4de92169dab146c3bc8ed522954fde3bb8ecf0efd43264b89019202e157c86453f5a02e3d5c390928ca7e7) (ReplayFast.packedGroup 6 0x3e3e4b7922d13323e3ab47c6e10df2488ab46c6850d0e3d4ab45ccad227632bab44c96f08c601249155687a6d2122c9135685812a0dec18a56838b4a16ac865530598221bdc6075327a64e4c14b408b8aa60b4c145d15681972a2e5c5c189c5170159fe6ba958b1aed59f648b8694acf716149db5679a6c250dab3bc68112321584ab286e90d2959d64b985d70e4e48869108a27226954aea9593b112d959ce7688f56ace3470c214566f8506499a75ec6810d0625ac4bb84af2175509e1d39426ab7f56fc75e566d92e64a9450a923aacd725bc024837d245559a60e781cb1301599e2ab9212accb0e1c1a75663abbe0d1ab30c17d046d597e1bd8e1cacbb246437a86852c39596e30f86210d29596666f8d7d2caf33cc6b68d092c2256eab27c3772c9d59565b792f512ce2e7c5d0947517024bf2b29c96d016e08f4869c96d21a6414ab27c2b72c9d41b6836896caca3341468391d919ce4bba83dc80520f5593e1ab834ea7db1c749f64fd9816e537a97dc3a90756583a7bec1d503b640da985d30b179e2f6a7e6c973122e44d27f1c91727a93b962cd8ee50b3154e614b8377062947561bd914f23a95816b028972a6474c8ca9c4f7f9efe54e2992cf7f26493fce7f98fe29f173e2c5d15327a60a2e92a9cd539264d511ea9c8d5c9ef73deca238fcd1efa4bea7f0cfe1288e3f6464a564d9fc23242b25cfe1191d3f2668d8fc8ac1f0314b074e45a19a25c4895866b0cce47229cfd39f12dd582e758960aa6eb38149ba55e19d525782aa1ceab2a8557469018f5123e65742a82d50512e9540ea818972a9670b14a59562590525892b09c4372c25575e0da95d6aad3049cab44e499c923912a30c75728c1545e0bd9516a93f527c4bb56499cd20bbc18f5647872e52ca9e7d3cf12d94f3634089770d064f329afc7b526bd39764b981291cb94d9e1619366ac8b0e5c14e937aa7230afc9c85643a38610ca8e0c975095e4702b20d369092d58fe9b48498a9630b1ca5854c9808a53228f7c51523dd562e20d958aac7b0e741409184aa37546c4b85513aa2625a2b1dc1f1018a44c2b1cc397053a45fa9dcd3b912d958de33e85cb0c0649228a9d15311ca45427e0cfc128d958d62b1895f00f953b6a768b96a5eb4c0c97a5633811203da800d00112d558c67c2915504ae25aa90fc935243d58be060834aac5b246490e562b87520eac7a856298d02486ab13c0b924dd3a4e21584291d2611244c056258ac2587ab11c5190ef9588689f9288ac3f1c9c49387d0ac3b172c34a561b92ee1eb449a949eac33158437a9196ac2f4054b0ac43d0855584e4b9843912ce175c45f9054a9630ea4a5856119a323f22b05d60b12e54dd69ba94b0ac1f031c7a8560d8f5a25dab05d3890baa4a92b04c5cf2491400612b9000ac0f3b4476392baac0b498c9349565088248cab01c1f3293558061be8350abff031493755fd817202f47a855fb8e4e4fb2afcc0f7132e03e2afbd323264953260558165299157d68968974abe73f7c7eb8e1728ea2e0285fcd052a7754ec68b90beabe322b46bb53c1a78225aaa49c65b292557be22a8974abdb2c4c0848b10a9c325cc6a88d571ade4cbc8d0907929c242d497f9501aa0246a2af5d089219625d2af4d1cb12dd579e65689d9195d4bae9758f7aabcb25b490689fd2445578e12b80f6abc3400ca0255df859a1d6c4b755dd97ae2fb2a7fc9670a3a53fa82cc0c526c550668d49539283153c66be91a8a317462ca785193a32625a288bd11720b2260295ad2b51ce6496aaedc9690bc223448f18a0b256157664b989172a05575e7238e190311525e21d9496abab12c489b55d392ea20fc9c49296aba30a5c9bd55cf87524e02ae6c5111f2d47be2ff91eeab9725ac25c9146ab9302e4ae050e19aea35dc8bb90e0ab8f2f8ca918be4ab8b259c11e9250aaeb409caba55c383ca07a44c05565aaca17644b355c1812249baadfc0a901563d42ac5c40b083225d47aa88a92b1556f66848d7d1a3235b47e495bbaa72356aad2c0952b4956e622e8f9aab6f1bac45c922eab6b15747ab55b392ea115495a55b192ea115492d55af881e227c4ba55ad81e2269407955ab825604bc4b386e70d2956a67c29276ab4f3e8496255a58636273c18c55a3825604b495255a192e249cc4cd9274a20325b49d39100ab2f3a9c751959712d95656aca8972ab3f3e8414f8e2992ea4a84502929ea0ff025418d50b792d242dc4b789690086117483f8e292119567637485610b31566ea6995999ec23d52acbc6e7274e4a42abdd57b12d156569528a012461564e41093892b233d8419a8f54ab1f246434a558d812a25aaac5cf611ead562678192b0ab0f1cec9545585807e544aac1c9171215491e4b5923f133e491a935c96924d6265c8dd50b7809242daac0c96d0d021b9c903557d9f2a55f44b5557f91a23ee2a65c9731ea64d84a65557d812a466a722ce4525be25aaabdc03f2af309847cd5577907e55d649a890aaae73894711924caae304b40958695122e25caab7c9672aca4932ab6c6e70dda4942ab5c09501e555a609e816d24ed559e07a8e3501e1559609985db12e5558eaaf8e1d229e3d52797c96f239632da9fbc77f27ee3cbc7ab556183ea25aaaafc0fd011603daaaec97703e64012aadc82f069d55665ca8b9703c607ac7aa55578706)))) (q (q (ReplayFast.packedGroup 6 0x576abf2c6650cda3d5aac4cf0d2b115f8e5f18becafc3501c28c9180afbf0deca3757dd9ec63d5abedcf0d0d255f667fd8ee71ead5f5e4149528af6b1a143439528a957128ca554e159c2a5ed2beacec70b2d5f4e45188a713055f46ab2924aaf9f22a47ab57cd92ee120c24f92b6a5f3433466855f3a0f242d4a3557278c3a1a5297fd2ff21695b4e241848713013ef688d8fbca20b4414b695763aec65c9caf94f7b99865c9cbb18f7a9f3f330c8828f9ea9c34414a705411a20a5042a75d10529d5538e661910529c553eebb1972729f555068829540a5e7330c97952e9ae4e5d8c974531999864c62860ccc321813f9eb938fe6a60b330cbb19727260a4be297bd72725ed4bc6b93976325e154f6b9397632a793f5eb9397631fad3f7eb938fde9fbb5c9c7ee4e17aec6385a984d76326114c1ebb1930717722f328d1ccc32ec65c9c98291a2a0f3441483c50b5a20a42d2be5ccc319955f26bb18bb6af8f5d8c5da57c599863332be1d11b21895f0641485210b315efe41493eeaf7b4094a2a57bb8a324a0ab53cfd12d4d5ee64bb848309424adabdbd26907b64ada816c73d2541459e8b3902d20c15ed601e926caf6725dc95b89c924315ec62cc8f8d06895ebe1be8344af5b3c2480c57ab9ff65da2bd4c347135a0d3abd3cffb2ed55e961be80c106895e8e4ba85e1113a5c1abd0d56103e6481abcfc21324855e7604480f2af3704ac93b57999f1a030494956a78d324b049b496a6af2f00c4b675795aaca1a52bc9c251020e58cabc8c13b24ed5e2e4ba85e12f1642ac7858692af1f48041a2578d86f60d12bc5cf031e2242aa73fd2651cfe3a1693c8e8524c953a6882930129d15e26a2e938eaf0f5adc7b194d2af0b5c449e757839ed22602b48c4b92d213fc67f88ff2af0325dc48b9628aeff397c7aa577d9c4a071abbdc12724ed5de664b95e719314416882896aa45b2f748e6513ba04a44ec4b7845305920a7c1bb922caeef1e643cf90252eeb156c7bed7692ee54e369c68f7d1f0d5dce2ce89f10b415dc67c6837d06895dbe4bb9227245e42baa1acf1128695db610d896aaed71a3c8ff85991d96418aa28c51128a15da634a90630d315d9e0959376aecb25c4390971eaec72eacab08bacaec311149c25525979e2f6ca92575f92ee122c90c575d92ee12c4b89c9772e264ae2badc10f01e55c36414970caeb335a468296f0aeaf12dc8c44f278c6218dc7935755a3e610aaba9d5bb1ad95d464b9889b24614ebe0ba93aeae9f3fac8d3574d8a3e00dc4b3534d81264d32ba5ce551cbe40caba4c5291ff956564b9889b2b295d1e3998ffcae8b0c744d1831e9e473c8c7988e28ae872f8c10b8be4ae83086c5dd8be517865772b9fc96d04ae03049fc573d84ae05c411e80ad046d5cee7928f331c515ce69b9973782624932b9ad56525495ccea5a842cae630e6c9c8572f8962479ab96c96f08ba0b24915572b873e4802b94c82f069d50a64b680c128515c3eb87972795ae3e3456c4f2d978a2f5c9d94f219e423cb47145561aac21a0c4b65725896211eab4ac0952d295c8eb258ca4ae3f25c4414971eae4325c41a7882b2e3f15848b2571d89160e6c85c89c9256d5c6e1ad9719815e0d2ab8bcbfb0d922fe2b8acf5101260c52b89c9e322a15c4633e867f1ea55c3e5808fdca7e70e6c9f9570d8a261df2b85c44508595c263ae87610b315c1e8558a1d252d5bd604596f4aa9b259c016954caa930cd440d95489f133e24019877cae0b095cb70570392e63d541419040aaab12e4aaa5701853e12e4aab56ff8652022c96456fd92da1ba490356fb92da1a0490356f9812a0c52b7bcff317da300ab7ac33b25915bce9418f56ade354ec6ab56efa24e5baab76d5092a755bae81b94cf0636022c7aa56e9825649e2b73d2ab1c7a49ca7fac9710ac25b6a96bc14925ad3fce9828ff29ef74c147bd4f9fa60a4c2c5ee8f9f17e24c4460393171fea4304b25931b194a57dc65d9329199a5964aa051a7a60a469ab72d3051fe94c3e982930eadc74c147cf56e186f602549648e1d206d5b7e4b9848b072a49a2b6ec29f21015b6e4b8891922715b66ae581ef12d55526aa48f54a4f7114c93d56d7815a041407b56d585224a22b69cd6312ea511c6b69411265e355caa08d53225a35f2b2ec5612cb95b464b68255209d5b3e05f804524d949262ee92491e0e1952b66c0952bc55b2e9cd8f111ead5b260a58400ad8f394c7aa4e39863e38e418a4f29a96a10fc79496c58a3a259ab61c8290a3a1662b60c97712321eb491456bf8592117486b518b994e462ab5ec04928615aee8ec8ce6ad7340948c0851b280d3ba677487c10f7e4fdab5bd5af23563d52957c9690bc2198495756b5888a05c4215521592da48544d39428ad672e5433c8b96ad6332b43d28caea7672fbc5dd8fa2ad2717f4b4993b2ab3746acacd56af92ea4a6451392a2a93b35d46bb88ab2cfd3e066568caf1f025272b56c9152aed5aaea1389bf21dd5aa695689f324695a9eab29278a7eb3acc75b93f4ad4b15643438694ad471b8c3788982ad43149c32d92bcab6b56d44b8569f9ece3d5aacdd5af2b355a764b582572d374914729919aad33158c2cc4e5b9cb649a2adad5b520315a5e37b8694ad2b095c8cd5693888a259ab48c975029656ca868c96d02fe434296dc56725b5) (q (ReplayFast.packedGroup 6 0x25c2b83d70712e95b5613e96d4a9670e5ca59504da09a25d2ab4c3ab2ad139267258e48aa2f545c4b44fbfaaca3efab28d6512a1161ae98e95f730d5638ec7191a6a7a30d6c9e8586b99b633d468492ed30d5499e9338972aaa35544c1c8980aa2b5544a8a52af92d21be49575905811e3d4273fce7f2189640e88d810521895f4ebe98d76b20320a4ace85132e2163fe89993890aba5dcac7eccdb31d163ee04780f0af2f0b04bcb5349a692231ac7cc96b06f60254c0091f726f960061bd896b04c20254c00972eb1d336bcc74553daa7a469abcbc1652f2d63de37986e5216563d67ca95e4b0f361e46ba58f3914635dac78c4a32cd15e76084979ca47f466c71b923e9ee724dc7b958ef97da3fc2897cd751aee229c6bb90cb2d06228c8975811979e3cb2c74ccf51a1258447bf975d31d159669948cbb2a825f14b2c4ff390c61a52974d2e91fe546f60f98257237961ce6849872a2b72f8c5f2915b302163b678792a2b1d74c6c67995f71a125844c74cd6312ea25cc6a8912d3091505e9949416b1cf405cb12528d90024a32c72ce17239d638e5dd953cad1b5a34b6058dfb1be25b2c70c1051eed61b6b08986cabe746a47e395f2b1bf07ccb9f554981fa03fcaa4547fa8fe3f22c6ed24b132a49327f4cfe92f8d5956b2a97c6af9732e4be558dba7a25c62c6ccf952445635e80595f8b1ab12b4b42829d06f60254b9781f703f248048fb952eb19f503cc67581f9916627abdacffb2f6a3c24c0f58d386ae0d32c68c2951ea951ae83c946ab19f5b4c93158cdaf7e276cb1257419c2e3d9cba09558b1972c4c0878b10a4c725cc93489b124c5631604a983322366312c64c55f1042546ac63d369091644e2a2fd45f294563164b783152ac63e847b290251ff93dc6223848706be09147b8576782c25d9a73fc9730202040c73f900ab1871c843cc877cb1832c44c28c11130a162fe48c8976b17b3d947c051879aea35dc865841b0832461ac5dc387306562e65f18be52ff3085cbfc58b792ea226c39992a0a2cf05848b358b586f641fac59c26101e162c64bb975d26fe07e47364feba34e445c7f5571392ee07ccb8958af812a0984ad65599842e5662c56ceb91d663adca8f58a5979e2fb49d998a52b8d53a68d38feb265f2f8c5f295c70436085c8e854eb9ada53ac9978d571aa644b4a74571986f65c62c55d4471ad962a67c6837b236d3f1688d8fc4b14f08e411b5267a4ca278c93358a5a8d2385ac01d8030b31628e7d083149cff04c473f58a19156562a797cb6f12ce25a45c194753115579ebe595e71e5d627e650988cb1070decc41589d99f633f419883391301626e7c392c8a9c725bc64b91cb29c56266900978cb12f301cb72589586f603048db56b79aea5adc6bb5893867655229c0cb9f2f8d5436a869380b12305ac96b588fa3a62e5ac46ccb72f953ede1308fb6b1032fb4c405889aa7e4c9cbe48bc9245a2f14c44988ba5fa385ac44cb011fb94d669ac8d04b10f336c67755c399f633f4bfb83390662570ac42ce731ea9620e0488314afc320a4bf058819942300c7f98c8ab0ff3bb43e8587d8a324e22c3dc14523cd61e6c238d76b0ef0dec90091b6b0d75844682986ab0eb4804ae05873ac226122c2dccbb26365f14afb8cdf265233ccc2d58719c2e2f12c37d14f062a3f0e7d08fc2b0db3dfcc35d53b220961a670b8fa2a2bb40dc8ae586799f633f4a399548a16b0dec06091b6a8d751ac7e391e9a3d242d2aa4c8212a9161967d1974eb0c733bcc30ccb72f96336abf6c9152fd9617e9c490aab0bb2e545cb95591ec65f92a71cca129c5616eade9540b0b33d9c8c65853ab7636bcc29515d863e0c6c149915cb0af300c7f9554f9c2e2f145eb4e39863e38e4aa75855812a5a72c29cd6d29d335f48d494e8b0a3044c4c0584f812a47dac26c29725114bc697891a6b09702ec04880f0b0934ca4add9417a82e5502c23c41908363d52bf0d0252fc1611628c8778b08725bc80b94231eae409450c872125356106393891528c55e1e6ba97871aed60fe05794dead435a844b452f98a4e4af2b28ccdd19de594497c8d04b07b259c24196d32cd2090c928583b811657e29b3c04501564d9abe8c6990d2e1bdcbe8583984a603d28b3c1f72ecd457e8af9166b06f17449605835a30a3d42c19c0952b5960c6492891f130560be1af8980a5e73fbc979582d8abe3b9c8c7582b9002546ac14c72510e958a64bb89192c51609e7ca9124a87f50fc7ab5825ae3a25da8cac92723295db65f1976d17c9608e12880f09ee71bec7b958218dea500cc0fd3951ead607612b80c1209d5a56b4a896ab0373c9ca49581986ba4eaac0bd26924ca4da4bca581581825e32c09c96d018250aac08c6a51305603e3939164b01b25d42f088ab2e0d602e060906cb013259c32d85172295601e18197b2b00b22a494d57f397025fcc4b458039d961672c00c1b901e15ffe2b08fd2affb15847bac9271ee95fee07480e724095fce97b97f2a6bb1c7c9ae57bf8ac25efabfcd76d1ea95fc606697f0abe743548f495f2afef51cc7aa97f599f60cd467e56ad8f5a5ab2bf9ce1729ba5d8abf8c0cb24095fbea319024ab2333ec67e94732b2244aabbdc13b2ef55fb63939138aa0725cc7588eb50baa540abf5c9730e4a5d42bf4c71f0e724aa2bf3c9690cca) (ReplayFast.packedGroup 6 0x25cc21f839b304a122cba056a789621ba42b093cd302e5a9c414897512e61a5478495653216654493c848b318e546c9ca97a70e360ceca9b958b0bc63bd485553aba756275ca5153aba97225a4aa489730736470c9d5896b1cfe259c4ba80af12de1cf44b9839b087e4f341bd978d2e36577c16882d331624efcca089350bc24a8c4558f0b1e22499c8b7812b32994eaeaa4897307364eac9b489192f6625aa9d5c9672a9225cc1cd843f12de3dc4a5c897512d2470c4b584b1015e0decc8593ab012a6544bc6914f3192577c16882d331623a5c8128f650bc2402cab1909b01f23e5478799169cff4da448c97b29d2f02548a78ffd318a446c74b8e7eaf6f0c0c93c594192de60ac8129940aca7577c21554b9aa92259c4b9843f0736448c4b494b92ca60dec2b0882912e60e6cbdb84ad08a625bc8e193cd0dd23c24b5398170d2a0f74ab2927909163fec9ca97a722763d5c7c68f610a4e5e3471c95df28a9594ec6f896aa97355244b989671ee21144224839b12d602bc04a837b2e325e341aa93bf319e52ac1289514af6f4da448c97b6aa935524a5c965312d5552621183b507666262b29c96708aa25d422e91c32ca655244ba896f0e7a249c130971906f660cc8f0911b0fba415aaa4d6250ffa1584414896f0e7a249c3ee90572236637c130809506f61ba49e680f10d321a547c6976aaca76334ca8546392de1e7ca2a8ec50ef94dfe9b193cb226152e6a5c8423076a0eccc4c4f25aa6e6402c60d8c116253cee5e792e8a97325ac4b394b91e7652e44b58f2523864dfca31835b2e314dfe1bd971b12ea0b44169937f107e52944b784b1124e25a4b29911b0a4e60cc9c4899f2e3202bc816831b23c25524862565392ce594c25894a512de577cbf4892712d25c6405798db23c215649da990b20ae53443ee8f9531893c961bd91c69e77637c79d896923865efc41489750962249cbfe93cd319a1584b1286e90d2a1a647848f2506ee5dc41a799532ed6601c1818f33107e120471488ed2f413c962588f2512dd3cee4eb98df1052249c3938f3b0aba1f4477793cd1d1d3cee4ba82d105a64dfc41f95df12de5fa425893bf09020afc49389690e4e0decbdf936d05f25ff4b05994b279a1584b1286e92a6e4094bf099530d2a1a64bb988b910b2420479d8f151e6a38a47a089829d1f1ba47e84e638a5259eaa31c9270e4e518c9b29718b2173e8439e9684a97325aca5c89272e321584c8554b992d2259cc6f97bf2c4a1584c66845312de12c449391c30dd25ff49e686950d323c247778f2508a625bc81295651052114422487272386577c15f8425083a4efc1bd877f23ae1df4a5c949b2a622164ab785191cc63a3c9b198430126626aca9cfa10fc20c7a792cf250a4e405cca84f2586f625bc77790250dd2158441483452f623e3428c976b202e3c9418d8ffd012e5014a73595186f641faca7c56323c945be2b1916eb057157cc155941a8aa20a4ca053f7a8c64fdc876594d85a261d49b14fc99a0a3f22ca5c8b5112e48c2c00d20130015d8615f9760a7570d6c9d5842309620d6c1bd93ab20fe4efc17c8480ac0302bcb00565392da05c4b295949ac9a3292c5ed8bd2d154b560fc92d4b28f149c7fe59458ac21ba47845943ab8244fac1ad13f3069508e4b790252846149ca2a5437a76a50daca0c527219164fea5a8445087e48c489a8f0b27ed4a362ae928cb1ef63dcc7f593d96264454588593b8aba20043e85939a1825f24c755937808e49b283fc4b120fd64d67a993990b9e44d2c3dc96b096207dcc3d59339e121acc3588facb23302a4c8c4fdb85ea0c6a816c975126a40b27f6cfed1fb564c6ab78694b25f3bac8be57e38bc24a8ac52d8a52fc564b62898f52b25719843318982b25320a4289959cb24f279c90c57fd8cfa1ba4bfe59259fba4bf2c91cca5324332ecbe4591f86ae5ea2c8ec08f24dd46766ac8d691afe46a486a8fed233a3f6a7f7c5191ef93dd633e8f74ad6312b495c57cbb11a5f2cb588fef2b8e5d3a8ced1e91f8e35e46bd90891aa24672b3cd3b52cf1646e64191a4a58b525467958d1b1a24b12c8cc09101f1645e88d91e2b19f633c4b9591599ea3422c89c37b32230254afc590fa40247dac86cb9503ce2e5a8d2d1a5311a5f2c8e58c991fdd642e1ad91e4b2130f74c0b53b3af26503aba0d67724f162965e7896b314a5d049d953199d6a3abcada588fb11e2e52bacd7591af1566e6ba959b1aed5f965ca97e5172d3f861bb8344af4f25c434697a6ab7f380c70295bea61f4c3c7f056e3adc63f82988d30f26213f96b719310a0f341e47f24feda0f23fb2be2d7c526315256be28ce0af935f1466f4f8b9f165f22993d3272f915b9660496e4af8f2e84be35043897a25aac1ec48730794b4693792d1208652544b858219ff66082bb5c68d2ed558169319604ad1b5a344bb58d5b1aa25aabd7cf8d2f5d60b6c168970afa3463cbe858c9b19225c2bf6d7ed12e15fa642097e8b08361044b8535d8f564d72b97d72f12d55cf60f9973cad235a444ba571dae3a25dab92d72512ed4fd675c93f4b20f1114a5a843f217a41f2794c43d1e51582e75a960ab0730ca425c8377011a0a7c19055e19d4657829bace0126e952467558ead2921550e7539542a9770e4c0b3843f2975469e37b8246a2cf0e948b357bfaf7e))) (q (ReplayFast.packedGroup 6 0x4c9c5c5938117922f145ee91cd15da4c1c9858bbb1efa6044ae38f8d12d62f3cb728b0104c24ba4987809525e2597cb268c8d230e538abf8c96912ce059c21f99cd12ea5afc4b7891914221eb449a995933a610c4bf88eaf1d6e3b84414855d327642849d59229109e54dc7be57f192ce10fc4b48167142224643d699cd12ea24d4ce984312fe2518a770c96f0f5a24d439e89671f3210fc0b398dd035e06b4400855f12d61a6477098bb0ff13e66ab293d4b167023cc5958ddb1ba259abf8c967087e059cb3b97f11f32492c0d781ad1eed492e92580e524993ce68e19281070e44ee0d7913a9f33035c06d9204a8c7259c21f896902ce284448c87ad339a25d449a99d30862470cb5f896f2ca6674449e882928c6259c4b481672d7e25bc50889191f3210fc3d699cd12ea656442795371e7220a488985572cce14643ed87d10e423df279cd929204d518e9148fb9205a4eac78290a1204a5f84a3194552e1a216c79c8fc5269223127ccc967087e25a40b387ad339a25d449a99d30862470c4b3896902ce10fc3d699cd12ea5afc4b7873d1f324b9cb299281328a4092ce9d2e7073648a27ccc97512de1cf449a92291f7240b41cd8f052ca63e62ce8c2bf2e623ffc91459cf86fe0dccb3456cf9ea24d8cb6751139052444ace6c39308aa10c2979cc8325e5672e7c291ba9cab238c46f92a0b30f159c909548b8e724e5aaaccb95172e55644b391f512d2522ccc34e5f9cbe395492159c992d604fc8f359c7a08625ac04a914eb38b4f2c1ad8346ae6f259c81b93792e6d670e22d91f3086167062239482b37f1e744658ffcb37b46e4cc059bb85925dc2cdcc37b069559d6b3a8972b36f20a428e8596b36725dc48a99b29e3b05f421659b590521474cda871b1e3966d62c186ef274e54dc77a92329e3b3c743bb59b3a6c2486ac6cc82f2f51396e72d9278a86350c4c6c597b9f2a65eacd8c83f12e966be860931ab35b380c70383b532c966aeb3491bab353059c9b981c6b3071bc4cc159a78ab24652cd2c55f0d3d668e13091fab343524c32a599fa926452accec65b2471666e164999b2f5e4faaccdc2c92945666648c90c8abf720a4afd5997a96a10caccacfa10e7a59aab3ac9272ce948d62e892351e1a4b02cc9c561232959d64b988bb2ce9636e4bb86811232655abced79d31b56646414851d20f966263779988b31f25cc45d85cd10924152cc6d10b04c225aaad8c975029656c2cc5c17d08696626a9b9290b30f075c7aa501184c24042cc1c8273305661631c914aac5b25dc340962cb30724f4488922eb1b36364078533990520bfc73e946d26720d92804c96b03f206d40db9008ad5b1a04b56503f84c240faa46c9751aca4224a465981a53a260ab0ec67d2c3965fea5a8432b2fb0f2492e595f8302657acbdcf850c863e6acb7c96b04c265bacbcd449270165a6024826132d165de6c291a8b2eb0504ad855f1abe235d299cd33906d150561649414b2e712a44c0570b82ce5c2acb8c927326965be4b584af0296466aa96c96b095e54b2cb6c6e72e224a42aeecbc32bba615aa43d2f52702521cbe3596ba04e561aa20c5df288165a61c19832b2cf3de4214596588ba5444caf8428b1e763cc6ba5963809212c47db9961812a54e490058fb830205ec7a8920131f55e3e1be978eb2bf05ec7a8595d873610cacadd9292ffa400acacc84d28c1655e90e8a2b243565561bd9562b1374804c7c4f4197da5b92a86d50d1ea13c565808fdcb247592cc914eef994a4b12ca9c25b30954b1667392c4b2531614c9458db821e3d52b4bd70f2d2d38e61aa836f069544ee0d680f4b22f14642cd4f0f94425c7aa08ccbb2f89594664191a525e65254b288cf32a764c849ad8d572bee5844add9410a9c7462c65393132f8a339ca7152c592de320c8e58c8b19765f14a71586d99ce320cc3691a5258a4c7ac36cc83234a4bcca4a965119e64d6cc365697a5ea4e02929d2532ade5a5a74bc39b27e1651eca3896eac2f0e6cb0b516f858a61329fcc96d03fa02e49fc52f392de325c8e592f2b1630d74bd45819857e6062ac5d5cf31314e561aa837306953fbe9b198149e4b3e047b1968a9dfb0d54a0759019052144c83e55b590365d92a60d4c12b6965064b78c9923ba627a9fac37b2a155d069b1842aad4f4b948d954c18e425302920c37b015e0d2abe8d5372df95d56a6f82bf016602d4baa583d85a20e742154ff590523fd2b5ac2bf2d69600615f96929fef24f43759222a0f341e47fb53ab92ce55249d5896b12e6459c1cd843f270a0b449df9800a707446c9e24f718962259c8b38167087e0e6c1688f7126c64efc24093cb226252ac2b1938306aa037cc1e538386960dbc9c189812cd260f412197d101a2084c92055bda652336caa08cf52b7952e6ab08681257161967ca9160b28f4094ca35873b0f261ca70bcca11c2e619464653ab92ce4eacc6f896aa757259caa4897307364eac3748561105252e44b491c32d4e25ac73f974127ea44e438d994113ae5ebcc8059418ac220a489c871b0dd225d44b7873d32825e2c7848efd1e4965064b786e90ac220a480c99410a4e1464aef90eb070e5ec2b53c9672a9225cc1cd843f275652e48e196a713ae44847f0918502da4802b53c96912ce25cc1cd843f12de25ac73f96a6b2035674c808feeae83) (q (ReplayFast.packedGroup 6 0x25d46b1961b30fa4e245e79231254a3cb4ab296e5261e4c5cc6385210ee64814777985717f2088c1bd8344b18f20a4ace5135885a52d489a92311e163d5c79996249ee348a4a4f92e731ed6606c948f52a30344d49188f0b2301534e4ba84550e4e20a4aef82bf2c46059c9738431296a65148c058f7a1ce25d2876d89321d963fe41489730e4e259c4b4816708ba0b24b858429085a4b9ca5a9229246263fc9eb98f6b1ff25a422e98ff29a625d425d896b02960a7c92f58f78a321dd2baad463142225ccbaa85132ffe5462baac8292b393bbe64b964d1ddd569e1d490e6b0ff20a44b98727127e24f4757855d30fe25cc3938a110b0616149b095a72ffe5462ad3cf8d0aba20a4914993b0fa22084776837b2086569c2cb834506361484aef82d101224aa4baa96ceb0ff61fc772859d11e61ec447587b30a263bac2d285a91dda169c7a991651eba0dec7f982ff33a20d1490095cf12ea652cc7b9980b3a30dec9b18343012257e27f9d9b92f525fae1689200aeab3d74a9b52619052518c4b98727123223dc930993b0aba1f44410995112d5498647b88ed11ea518c48c896712d2059c508893f127a4984baa97eb05925ebabf5c97512e625bca3097ff2a6d5d564b381672eaa117416499ad08520eccbc7575592ea20a44b3896f2eaa52d4c8397eb0a323fcabaac97512de5184414897312ce059cbaa8975105225cc39391c3278e10c4aef82bf05a644fc7ad962333a15d56c5b97551fe6559428c8f712cd95d564b7882912e61c9cc5b975507660ed47f9879f0a3261dcc639898aeab259c0b3938508620b444b593bf25be626ac3ec82912e61c9ca5a990730fa48c2930c9730e4e43a422a83a72bbe0b2415f843112de52d489a92311e165f827b8d1330b356746c7f95051fe64a943cc8ef12e1a3d4ab11c79f2c45631eaef877c9fe725d44b9872731fe54147ab8eff2549518e48c896712d2059c508843f2d7e67344b794631b5a0e6c47a88ed11ee10c47f998c712ce059c21f983d0736674421858c7b18e25a448c94631b5a28447b8896ab18f59dc9d590a11052470c1cd8967087e15842ce8599318e3b2c93091792ed161fe2ae987f0b393dc64b3843f02ce0e6c218845b089a259c21f8f71085567467c698f89fe723dc4b3843f02ce0e6cb5f896f339a25d4cac96532e6228447f98967087e059c1cd843108b611349c28f7112d53fce7f997ff2a6d518e4b3896928c625a4ce8975512ce10fc9c281672fe2354cce6954d307a5afc48c893f127a61b44ba896912de0e7c4148967107e1c9c0b385612b3a47fcbe08765226621d42e794e71eb65b3ac36c96712d2059cb5f896f33a22844bf88d5312323fcc4b48967087e5d549c2839b33a22bb4bf88d5302ce6734b5f8d111b0a284449f893d0da22fe4c36554d9f1a0dec1a25755b3a2259c576896902ce10fcce689752fe2354cb5f896f123234446c28a11127e24f4aef82bf2eaa2fe4aa6986d11ee6564bff9536aa9b259c4b481672d7e25bcce882bf14222464bf88d532bbe3fcac36cb0116de259c4b4947517065c3c79789752c3625bc8e58c972a7e4c9c5c5938117922f145ee91cd260e4c2c6419311262e625cb258ca519765f145e78f2d30ae322cc36954d0b162c4cc71554d90521c9c83e877d10c6457c7dd5755857e577c4b381672d7e25bc3688ff390521c9cca297770ac23fcc3bf59d192d2259c0b3843f2fe2354cc1e8919142224fc49e99d12eaa2fe4aa682d32f1225aaaa6c967047a059c21f983d270a0f04aa6978912d55d564b3843f12d2059cbaa8c83307a37f4b258ce72316259c4b4947516de54fc5c18b8b270260447978b011fb9462ece696bf12de472c64b8d111b0a2dbca9f9327260e51d45c18b8b27022f2498598572dc6322c98b918b19425f14c46949519e64c849ad96111efe4414a9d94811dd2218c7704ee9abbe25d441f87271dd221d42ea935910521dfaa40c96702ce10fcc1e938507820e7cc6e99c50392073466897f729013b862b08694a6b340948af855f0d313ba63938861113a4b0434a915f1dd21dfc67e87c326b167464b38167087e67344ba883f2d7e25bc3d689350e7a674cce884312ca6470c770902d10b64e243cf94071d8a3ff2bf8c96712d2059cb5f896f239610fcce68d631b0a5fc4a7197551906339c64b8d1116de54fc993930712ce25a4a3a8b8317164e045e4930b16020dec0578fdd2a163cbc6688bc517ba47349889317218260ec962964b194a32ecbe48cf3264257dcc39967731b937f64b3896902ce2dbca9f932728ea2e0c5c5938117922eec5e18bdd239a625c5fc896b2f1237f46ff802d2d9d61ce0e481cd2fee61ca962d8112dc960ee07e983aa9c725a44b3946312ce25a40b396bf12de472c64b8b6f2a7e4c9ca3a8b8317164e045e48aed2e1e3cbc5e28bdd239a4c1c98598112dca4c3c98b8c832c96329465d97c5142224642b086950d3265145dd94e32cee5fc4673843f339a358c6888d8516024b141bd85611052259c0b386d1018247fcbe0976b249a3d9c9b9808b021257e2962cbf930ae322c96296512cfe57b4a9ecbcf2a795f4ebe98d74a8c7059c21f983d27225cac1bd91b6a9c72dbc4b3896928ea2e0cb878f2f2fe2059cb5f843f339a358c4ba89191a2236145088eb51d6e46342ae8eaf2a7e) (ReplayFast.packedGroup 6 0x4d667eb9358a46b48d44b34ed59daa259acdad9b512cd6626cc4896cb31b66344b459479d62651acb5ceab32d55f46be8896cb477577c1a2523ba47625ca82ac43f20a9671e49a99c6b37f66fc4b7503fa07e25a2c36d86d12d1522e420948aab0f2104ac359a3b34625a2731c60b1cc5652eca58972a51b4a344b8582bb05625c2b58d6b112ed3fde7fb896c9feb3fd44b84f73919e3dca98cceb7263168e61d881f72a61486e4bb9227144a486a907d20f12d9430e8618976b3b7577cced500f8c12403acc1c8c1330565663d89958a5b320bc96c5413a82633eaa43d4872ca9487e90f8976b46f0afcc8f50f79d4e3ab44bb893521ed38367068e092ab139d67088e0f2ab1497e4ba829524be39d41905a3584c2689a88ec97509724472d19d02524fd68c625b84a72cd168be7d087390e6e55544ba4ee18b963b82d16c8d123b625d2d15d361286a59b2b47d68f12d968a614a81432015689e04a965eb30f1544cc35a25b0065eaad11c429137e10cad10c973107e245c9e95757aeae3e1ad0fc39d27216876b88924b0d29686e3779802b433657c874588b9eca4822bf9d7f33115685ea498facb2af655c4bb5a15abbe599acb6c96d274e65b27f1cf8d2df5531e4b994c70b9e3f8aa1bc5dd0b9250dad09c96d0d025f42cf8c40b33e1559e1be9566a4b346e4bbb525d92ea49744dc9258b4230b44169945cb41f1e7c94157bb922e3f8c89a90252f753ba64b386e7105e0d6ccfe851d2a6e3ba43bc5a0d86b20d4cb34540f86b20d4ca075a0b870e02bc1a55a098506498ad03c76b204a1da4772566fb08e59bc7aa541399fa51cca095a0582ce259ad01c681122e489ad00cea5318e178c42e94b6acd725bc164966ab3ff5174905566b88ba59aacfec9670b9653facfdc96902ce3d44b678045032a437acfcc9730726503c82e59f785925e92cfac9f10ef567ce0e8926ab3e3559482e59ef84ae517482759eda376387c7cd520fa41e283490659eb93764952cf4c6e90b36167428c855b2711679e4b985d7122e4e6acf2d36112ed678e3408917245150aeafe942ab3c310f41cd9384b3bf1a042eb86e71fc55886b108f50b3bb0e0c079523b8bae245c91d59db9f421e1c91559d999ea4c84afb9329234241e497f91a933af35f46b695bb2c2267568668d08a69312c418a5667a96a10aa925d369122e5ecac5dc26112d559fe060837b12d6095cb429951012a3874738969dad3a3d52b28c1710c1a25b2a95d52b0855622e5c0896912ce2db48fa988ab0e7201c4078982ab0f1c74ac352c59f421cf418c54e382060dd407b56af92ea2344b57500f8d12403a9abc96d0d024d5a9acd8ff30ad3b86373958eb2eb25d47aa914132e9386e683953aab071a04ac14e239c46386c0794ee99dca4092a40c96902ce1154a679191231725a49b98f55028249aa6fec14b04c2083a710ce211ea93f362eb8fccb0db0724c36525181ce03a4928586d827e46eaaa6d3af25ad5ba64b9843f2dd225ca8cbc6810dce465a729ce53248956fe04895beafe31a047a993610b9e50daa7ac45529e9631e2f19436a26b4f54a1a8f56a75b25a422e8049334566061d991849c6b390471a831ab35725a40b199aa9e5b3e148cd587d9c1e382404590370635534e32f81d712d13dc67c68344aacf3d4490080472acd63feb87930317164e04c0850ed92ea0a741d49690a0ab52d482a52a5853a5552ad9c0af06ba66e2771c167087e60f2b86c9670bfa5262bffc51d117618bab00c35b2c01518e33f9212a4c3158c03c951ab27720a4c9d51cda39a4984a318919142224fc49e89732bbe0b244b782bf0ac21ecc3d887272ffe1a647a9915f2e1947368e6946312e65efc1ad97189dbb3b74771951a9c9311541d38430a303059c226987f887210b2930d1cd06f6471abaad7ff2a314d76a73935ca39b47347c6975512ce25a48e6946312e6160c2c293611f1a059c48c926130fe20a43938a112bbe0b2415f896f2c464604a5a8e4926c656ccb0d9389254a0dec04895652bf20d2cab990ed2ffe5462876d22920863f6c876831aab6725a4aef82c912de39249b18f8d02ce25d422a95b30f5a3fcc1a099d101224b24720896b097209848c991d4ab6725d44b785830b0a4d8491484bb2b665ffca9b575586f60d12ad9d35d25523e84c414e498b0616149b08f5d2a6e5464bf492a92452410c4ba8fa11c920eacad951cd96de25a45c1896728ea059c48c94632e1e3cbc930987f1b5a54fc9938b8b27022f245e28bdd239a20a44b987271aa234446c28a11127e24f4983930b2eaa63fc4b78c9723963dc4aef82bf05a60b446419623262253f498b94d3107e586ca30987d293e25ac5e790431e5a5b94cc0904308aa10c41f49684b303358c777985717f25174cc08e492d2966069b18f5b2ffe6602a69c96f12ce25a415f89730e4e20a4aef962302ce25d422a94d3230252d421883ab26c63d6cca290251eae5c349d697ff1ea53dc6baa926128c625cc48c8a1112d2259c7b8893d127e284448c946324c225a44b3816730fe5d54c7f896f12e61c9c6c288e9226a20a44b9872702ce14642cd99070b5616b4216845512ea652c8575135a26a25cca7e896f2396325c6d68b6f2a7e4c9c4b3896928ea2e0c5c5938117925c3c7978bc517ba47343938d5102ce3444983930b08aa))))) (q (q (q (ReplayFast.packedGroup 6 0x41bad3ad9bb1ff269847c6817134be69d41bd95df05a60d2c1a995e2b4e33fe4d308f8d02e269c4d3a9a5f2bbe0b4c164837b2a160d2c1a995e38d9a1b044ba837b12d225bc4688f8d2b1a25ac9ec825728ba690caf18fbd046e449481c8051047258c4a9b8fcb1c7e1ce408a85a929a169d61689a5eb4e369c4d2f5a73895a533ad38cf8d05a60b44d38970512d569c64b5825728ba050c8d758e7a006639acd9c9770f6266cad37c9770f5a66ca70ac2d31c293fe64b58f8d04ae689ad33c5830b0a539ca9b906934cd63c6048965eb3974d8448b921ab4cf1cdcaa156bd80ee020c9375a09a24e6822a64c2d329914d0e9a1978c9c9352d472459ab91763f32b04d34312ed69ae7ae98471fa552ae1c291f0a3af28543be5a61b4c225aad2fcf8d06f60d12d30da611f1a697ad36c43f33996986d3093db12e9611e2b1994cb4c31b1c35a8f8d02e269844b5825503e608dc11f8239302a577c15f82c912de611c9b1808f1cfa69b47c6896b34c207cc0b898150d6a1b1caef82bf059225bcc239363011e39f412a8237047208fc8eb843f073652acd3551d7b4c23e344b581f30b0616149cc8171302a1ad436395df057e0b244b7984726c6023c73e926f0ac6095411b823f0d9a475c2119609302a475c20f842334c20e9c35a817112d63e340f9936b0d8e577c15f82c912de611c9b1808f24de158c7e885830b0a4e6473e8255046e08fca45871d335620bcb5e59abac464fb4cd581f302e2095411b8239047e4da44938917140645444b890430956128c79c87390e3a2604b349a6710ae437471499cab3573c2434a99ab0a4263c403b8e3d12e2656cca858f1aade4dcc7b3952331e24912b04d5372ffa58242e790931fa625c47c28ff922a263c48dd5a6d92e610fc1cd94ab34d210c2d35c43134d3113422d8980b1e312acc7859aba1ca440a73ec373069639f4af14f3986e60d4c1a55a67a47a67d444f9a66a3af1ad4d30817112d63e340f998150d8e577c15f82c912de611c9b1808f24de158c7e885830b0a4e6412a924b1e121a54ab285d70b9e54dc8eb882f2d79475e4b787390e3a588c8eb86ad096249128ebc96f204a4f4c7ab91d7296a3d9c926843126e638ec79c58478b0616147ae83b525be459ca9b956512e61c749cc924b27aa582c34a90250b1e16443be5a65b4a610c48e19298addf0b247f05343874e0b441698f832d615af67c6837b069569864bb9a61109e2134a9b5a619f1a25ac12a817134c208dc96981f126c60dec7b85a61847a088411c823f1f1a25acd3089770d8e1ad4368837b012a5af4c8893d912de446c9a1896b012a0dec9ec911b1f1a5af44b7984f04aa689c2c28221047208fcd308973087e25dc36386d102e23ab47af90f70e7258a44b883451f7e577c1a996ef2d3a69947c29a632b8201dc179831b096e129cd068981089a46ecd168e291ffa611cd335343aa6e3d74c548fbf1ee239f4aef994d0ac638ec9a182f3335645ac90d921f122624343f587d70fe240ac94a879d119a44548af9031251e69a2cd5cf5d06f66534c888e7d012a5af44b78255344e25cc0b896ef2d3a0bcc18d916b096e129cd3289811f0a178c22699aab4d3171c8125343b1fe58d49a1836cb4cf1e8492b5a6586a60decc278095344e10fc94c90dd23862344c368431206e0e7c8f9831b063a653425b84a700ee68344c08f55308e39be7379256ad3b410cce3987d2d395bbe4b9843f09720e4cb775a639ea247ccbcd5a61b4c225dc41f86c71f1a1b4410f8221122e489c90d9043339225ac1bd80952bc638d48ea5a619f1a05c412d82371f1a25acd2fc1ef03e24d8c1bd8344a28725cc1409142b4bb2c4cbce8b10aa8325bc1c1829f2d115b767d096dca95f25d41c994aeb3af0b24b554f978a4a3e5a990ccdb19ea4c84afb932933ae5502d2dc67325053f367e68972a43f24d490f8a0f24495f2ec4697cb0f4632b2d2cd53b219a34129d2c6052749649e4bb992722a168264b98f5522826822d2bd6832fa569564b393a7246548be414892111721bcc9175a5388aa0e9c2185a51ae16666c4b35a4f875610a2d12da2523fd693615f970ab49725cc21f9126b4931554bb954f392d21154a7959f5b3ea1dfa8b5cfa10e7a5d127dfcf8d06f60d2ad23c3792311421681b828324e965ce2509972ac5325dca8c9628b29f25d414f9352ab7f07dc0fc9202afe75c3cbf954fba9f65d8c4b353b78eb24edacc7c51d0dde168a9e5c3b507664f2cbc683b526c6663c1d993cb073625cc48a84752e325704adf994eb31f0ed41d993cb07360e9c4ba847508e21eb4a52998f1eb244fcae08e2b2cea3fcc1bd90853131663e1da998f26c6691a842d86f084e107c06f80e1054e554c90290851f7d663e3d68475076a0ecc9e5839b2a320e9c4ba847125ce3ec4213841f06f60d2ca85896b26ca50b4cc789730e4e245404991310636158c06f80e10b9e45acaa995932cd9691e1da83b327960dec1a25a45870e0b6482b5a43a236095c0785a418dee1ba48714ee986ae3ba27c5cf8b172a4c9ca9f8b6f16da270c5cb5a3f92d2259c0b4860eb47b259c7bc8188b1ff25c44158364b33f1d7c3908761333d5e9e34897a6acdf59bc4b958c79d4a631aa60c97110525302c9ad93512e54ba67eb92e8b3df67bc4b64fd79fae63fab67d95f2d9d) (q (ReplayFast.packedGroup 6 0x59161689644a98b53142cf53a192e6173c9d05a5592ce3a9c75188bb0a2a6952d8ad043126a4ae2a7cc2bf29f16c4e1bd80f6b6233ae4a91506f99f6205c67e517b8dea45eab19d633011241bad87c9770f5a58b2cf5d9eb1f356b061d39ac0b61b0eccbc7550f83da543ac3fc44b30fd451e4b584af228d6c264b89b0927556c2e1329188b613428489c58f782ce4b9c7ff843f12e620fcc7b5b0786f60d12d82c97112324a12b44c96f06fa5a22915c96f052e0b1c915516992d22e048fa9aecae6b5494c4b520592e6554c90295932e695b2eb659168ab73059cadc5b03a2360b6c82b5b01a6fa406ac53c24d314d6bfe22484511301448e4b9839322456bf69b4891724315fcebf98fa2b5f7410c8a9576392d6023471b9244b0234b9c821847121854c568998e28a20f25d48599106a8274d249be53e58cfe4f92c45d88b2825560e41f9582a6274c4c98a97791949595625696eab5df6bbcb2a8aed015e5e32b2ac96716023f74b2a8b6f30225d8c5898b112bda632c2d7896b35725772d7cc04908ba48aaa5bc45d296d4d261c18095052e4d2297ed70f25f96bde06e8f76b5df0b441699aeeab5b01241be95acb08b4094c2294a0aaf325a40a59578b0b7592c98b8ca52182616ad7ac9730e46226c91855dd92d62f3c0f98bbb17f25772c52d8a530ad6a56b11879f0a326a52d79d13333d16bc69b191c6b5df4df44b55aed97164e02d00d89734022fe2918d23112e56046c08985712d607cc5fc54379aea44b41dc8972b0ab61544b54ea59d4a3aa47568689286d6bae8e19432b5d355948a1527d92de1cf4466927ca44348844b94efd86be3bf2d73c37b2d9954561289514b05f0d2c9ca982eb5cb25dc721d37d2009602ec05896cac832f6c5f852bf92ee12b495f589f92de325c8e5989ea66f4cdcb204e379c6e390c18d5ae3972a2e5c334866f13056b8675186e92e2215542ea8694b34317f4cd0551f8baa547abeed6b32fb964e6641964b32716b7e09c9066b5bb15842d15ac9b59225a2747c6811d1d6b6e379893d2a696b668668970a11f0b2484759399aa225bc64b91cb194a4c5cc9c5ad788ba0ae4b855ad592d612c4b4a5ad3a5ce470c1f392a0b5a34b9c7c283eb253d54beae5952ea17742ec4bb5acf913a178484d5acda08612c49135acb8dde5c442eb85550d296b260a391bb032249da9bbc14526ee06448dd5ac7a00a25dacadc97132b65efa791c9750e6a5cec7918fa4a43f487c4bb5ab78dd26ada798cf3133e961cecc38f56af0733ec67e833d2f0661cab44c96f05325a22919d23312cd62de4ba883f316d6b162299ac4a1df0b2487751219d6e3acc9e994b522416b161648428b587259c28e9236b58325dc25792b8b57f1a0434d523da236470c3238f9aa46348c4501923cb57b175c3175abb97763ceac9cccbb32716ae6ba191d12b8d5246426873929216ade2ad9772b56b470c2185ab392ce4e9cd58c8bb0bae53fabadc03f2eb56abe404929ab51325acae59a88b55b122c80f5aababda6166a3d98592ab16aa62aa8598b54f122c2588480a5d30a048b7508f86ee556a84bc9750e72425c84759fd92ce180ccfe4ff1a04e487a919c51d2465521ea7d8bbb1f465c3ca4398111fe24ba4bb695c71ece5562d52c377069d5e460949790b547470cd115aa192ce1b9c82f5a9f8dce669a781c2610296544a77fceff1e056a767838f0d0d3d6a6e7a994e71cc5474e5cb8b9517c62f94bb686ad23a550ced11943308516a660988f54b52f23dc47e99f705920df44b68f71068a02ec05f913f352e11749c38428b52f25a4cfb837d05923dc447e88f72df96a5650a87789e073c0c34d5a938bae6952d48c96b028a5cbad47c14324b56a36acc974e9e5f53d44ba57cb99426234be58cae9e2b2eec8e78f151e5d5666bb69598b5170e4c2184f37941248da94ad2951e6e49fad44c4b92a5d6a1e4b48181008a40fad42c9750892100c92e5a8384fe613280fc4ad203d42ee25690bab50305c4d165a7f9ac60fcc6b25a7d816e03249f55a7b81823ec2d3cd1f3272169ded3b896d06f642d406083452bbe57ead3bc6812c31657621e995caf0325dc41f97809f97259c28e905eab33571c4b58f612e863d527cfcbc326123e7c5f18be52b8e56644b557e391565f8a85bd0b712dd52de9018428a0df38fc92157dda8f65f74aac5a0183e625aab18d5610d02406a749d2091ec2504ad04c9190ac21a627fcd4b5238610c2d38c2d11ee146f62c291bd12d569d64b98283080e605a8ded1bd34ea25d4d388ff90d8e3e3436881710b0654ccce58973087e0e4c218983d29521124169945d24164b5c11f823926c6023c9378e7d00ee26042489a08b397672c4bb5a67a6c25e028ded9bb12de69d44ba83a712d607cc25792b934e23e343668171237a54cc12b82392c0644dc242897334ce3d749718f8520264d8c1a383531d25578ea5a9120a8af214ca2b5a75b4ea08f47c6817128420b4416999ff12d569d6d389a6112d21b1c36885850b0666ec4b788d134ea578c16882d32c6224d48139a0102e269d4af182d105a60e9c7c1906f2bc60b441699a6134e269d4b188969337625bc8499a66a0df25cc21f913707da10c2d00d0f724363d4cc6385e33402559483794b6ac6325dc7c1901d12d5578e7c6837b068941be4b9843f0726) (ReplayFast.packedGroup 6 0x620e04895c108e60c6a89bda69292e10c2a30c37b2a15462622d9188a3cf69a4a4b84309ca716bc2d4943cb287650c4b88e5312de479c4b488d112d6025425894611f1a5e341bd990b057e0b449df834b32b21a0448c91371eb657049da856331064ce44b49959276a23447c283f322114ce6abe9537109e424c77098c70bc640e444a897312ce559494c911b08160e6c80f843f052a03e4746926501a64ce289bd94312e2394c4b78f8d2f1a65649b18f5d2a6d44268848969325214a406991372249620e1bd897131060c843d688032a3544de7ca9b12b4c74ebcd3152c586b65c62ca1d1e712d2394c4b7896b012a12c47c685830b0a650cbc69027258a6544aef93bf226e25cc8499396a3cf394c4b7896b012a12c4a308f8d2f1a0decc8595df057e4efc1a591e727826a44417994d0ac63f4c89b8681060225cc24089fd1d1e245cd688695286a1ab442c98449fa725ac25880951f1a5e349df93c1352265342b19363057e0decaef82611ca625bc4b889190d0265647c689fd2a6e6824ca280f11fa61ab4bf0900912e652d4c4d5647a96a4e12729cf8d2ddd38f6cac8f52a8c33e34a30896f05925e32b63d7632d8d3ede0248fb6a8c325ac49a99512086518471e8e0f126a25ac04a89fd11da23c48218f8d2f1a4efccac967f339254dc4b486091ca6488aa30c97132873e347df978d05e60bc416993bf32861202729cf951ca655f271ec96b126a65441bd858311da23c47c69a3b1c7a40dcd139a351f2a095c4b495e5276a51849df978c9c7b3e3449a837b12d60254821914f32a227f42c288ef11c225c4cac88292a6e3d74bc693bf329a158c71e8f551ec25ed2a13d7631ea9431e4b88f651c163d5cc4990c6a8c325ac4778a2b2916518292ac96b012a095cc2a9562a9a7559489a5461a8c225ccaea8970b1370e6c218983d31354ee67ca8255277157fe03b808503e257faa25c96903ba25a4130944ab01f249cc075375a2ca20bc1a7570b88aa5c2acb5cead20d265aa7f0c0c11f1a41ca890c967292617f437394991eae146c81e8edfa2965594a5a9278a7ef339ca845ac1b58225da78dc43f02ce10c2b6dc56300f25b6a76dcedb1e354a264b98917107e68847ab8a152c1565f6cbe9288abcf147477255af9aea35dc45895af172a2e5c70697dd2f0e259c336947512d16506ca095e731194fee9fd93f6ac93400cc9d5a259eb64d8ad45c455351559ae4b7966b00923edc14b9200b42718342184ed7811638d4afc533fa67e062ac26c9692cd2059c9354e079c0e37fc7018977227e6b92d4fd711353d54461d38480b2cb3d7ccb253e392d2012423195789f4f577c7d393e312d25444aef94a2aa233aa4755951106fa3dc2a88d5110f6e11bcab099f72f520df44b6882f068a02fcc268ed712d64df4d0986e911da23d447286950d3216742cc98032aca418cbd3851d12ce675c7919142b09b55849fe55adb3ae25d29f1c47527c625b4aef93851f4e3d6ccd694b7137e259c22e94332a22160c37790731f2a1edcab0855527fa025cbd495ad105e14742cc55119eb611cc23a8377069e20bca8899f712da0ddc1a7882f29463dc4ab0984d344a6134cfb896d06ee0d3c41794a31ee23aac7ad8ea908e611d4ab096493426155437493fd11ea2394bd8859d1e12600c04b851d1dbe3d5c18a8967053e4ebc4ba8e97224168964b88557344954464b499ad2a223f84c1a9a971f396136cfb83771ee2558447b96fcac935924c264ecba3fe56747fd86e91d965da2d12c6e912326892795c96d2ee21ba494859db92e21eb47ce4fa7b3ee25b423984752ac2577c7d38969335a4e1422e94b5085250ccd118967333625c47f09a972f520df4a0a978f0092647c4178f7133b64e1c377851d11da23d4839909f229616642cd8ee51f2a3b447ab8f2b1ece42a49ba80972eb603cc0848f5529a649547c28141253d4dd6ced87f90f1248aa7f0d511335a0ddcb77834f1c666594b2498349f4f6a5caef8fa71f1a3f827d3d5df2f520df44178345017e3d3447a896b26fa3e9c9ba99d7284e42847ce8967296a591c7e64fa7a82a25b423a95df06fa0d1405f8f4d11da23d44b586e92ac24df47af93b524225ea441789751f4e25d423a94152bbe0df41a280bf1e9a23b447a896b28264df44b6893f127a5ea441791c32e0e5054aef837d068a02fc7a688ed11ea25ac4ba896d26fa3d7c49f893d1c665ea441785e31ea63afcace94c512e207dc239942512ea25b48998e291f425a141be945f3132660404a832132b60bbcbd45425aba225cab83d70725323e84a128f9d26f66bcc4b94fa7b446665c4b38fa7301242c47a98ebf1dca452c7938f569e9b5584b7e53e1a38a4f827a7cf4f1e9a3d2c7a386592d464acab11c8292c4569062b18e2f34823f4ad90c5631fa56c7e49a99e2b63b22eca0f4e579cae41729cbcf5320d24e5ad8dd3690916430a91cd5df059225bc812939f12d21154815911b2472577c164896f204a40ac9cf9b1aa4734d8ccd1896a9e6f3cdc91c5b1b92d2446c1bd984b04c225aac93c917324d61d6391929b10360cac4b8539f92de409481588d10a4e4e7aca5c973122a652a8ddc2bf08694e0e4b49067270646ea702ce051c0661d28c5c049211938460b38e111c1e382c22a918a9f2f143c7cb5b19a3e64fc2d8bd02712ed))) (q (ReplayFast.packedGroup 6 0x688c4b3934312da5ac4ab086e7332546664b89a372f5220bc377851d2466215483e55c1b2be02ec1a2546d907e25dc97382d105a625ac9be901aa68720fc9a156358dea3f2a9a1c0c1268625dacadd2fd30d16c2e1c29b0ab1071454d494fb580923ed27f7c83f25ce5ac41f783ed1fde25b44b59883107e25dc9df81f703f24b9c04a92b706f60c84d7897a905e2656ac41c96b07de0fb4b42579f92d60944bcf4fef907e25dc0fe81fb1fdd4cee04b896b04ae07cc8cd555186aa5542cd4c45533514eee84893bb1c763d529aed35d1ea55f5ebeb8970a33f218c433907c9fbb3f749c097c72d026492999d02317165f1c8b4973596de6492787cf0f12e15a5e4b38b6d23ea5a5a787c727124e3c3cbdf5309a6125cd2b71d1cf35764c2ca9296e2ace73c34b39569d926a5a727f3d0231fcd5f2665e97c8a92b32f4a4a57c5997a5f12989ccbb29295936b268ca6ac97592c989533fac96329ab72cbef2dc9615e5f798569f173e2c5e355d79f162f22983cf8b260d4c9e9938bc6b5774c9c5e451cfa64e4c1aa7dd4fb239d3e8ea7d8fa2a5eb53ec5e2570fae1e4bd2981d70f26053f767ee92f4b48352d48e18432a6ef4ddc4b44e2d9c5a69027ebcfd73575667eccf8966af4f1a3cbd3570781825c1a824d2e7209138660da8e192bae4cfc7de5b01b60225da7f8cff112ed3fce258990ab5973a8cd654e5f92d625d472f9a8eaf0b5e144b64f3b9fae3ceac63cead318d565eacb896cad3717f437c86e30dbd3dae4128f6aac0b213cb025339887a4ce2770c6891dc1603ec078970a41b25ac04a9000ab7356e44b4518ba31625a2d70ceab35c1401680289769e073c0c4b45a03b40625dad67dacf12e96a0e15a9a82a9570974a5555b7924656dacd5d9ab12e55f8ebf18974b3673aaccd9557faafe25d2cf1d9e312ed651e7579946a5b71ebc96d596b9d4e65aad81d1c33605384670889689d4b21247524e15817e3852d22d1c33489522e3ab948a9cc71d647315b119d626c429fcc5fd29266af27acc561331d565e2c29596b527259c3739a92b52f0decc5750bd9776502ab9ad30b2e693cbe97390271e5d5b8ec4b96e2ae6b5cd4b7150239fba4c0ad5cd76d1c1a5accd5c4f379e6e259ad02d99b3409570eae181df03c26272b09d0a122c945d68509174b3636b3425c99b09e9b3d34b099023087e42f44b49a9712de3d643d6837b0f661ec415f82d105a64fe49068f590f5a5a6a906da9b241a3d747f992011ea263c4c2580911f7a03dc02880532666467c99d98831c760c14b1a5883b29a620ca3680912b8211cc8a7546d88e611bc72082f528da4664c375023a17a25a4d4b896f1eb2584c3d987b112e648347a6569b815e0dec4b584b1012a4efcb4d9562a41b48349fcc96d27f203048119362a41b5ff4d4d4f4da17a25a47ac87ad06f6584c47788fb11fa23dc3d987b134f63dc47d8896d017602fc9da913f1e9a4834d11896b238612c4b4280952afa3e84a9793dca17b42f4258896aa17b20a485e84752c26059cd4b896f24a242f40fb896aa4a33fcc92884750a2620a40b39907085610c4168834331f14946a8c92510f5a584c7ac9451226e23f451185212276480477197fd12e54946c83842b08620b441a198f8a27751440b3837b2f1a3b5c9b197fd012215844b991d5087e072492950bd9eb2584ca289a9712de44dc85e8f5d2a3220a42899907076a059c1bd8431325202bc92080dd2276494285ecff31eb21eb485e837b06864d8c76b80913392475285ed8990766584c7ac945102ce6a5c4b7842b1dc642f44b997fd2a3151464b693f9302607ec7f74e35811638d40794f599eb23e5447e88f72bca3d644b687b10f664ed44b4826112d53d6612b896ab2031584ac750bd888a52d421f90bd320144deb2e951912d6584c47e88f70f661ec4c6f93a73312637cb9e9928ac27584cb2e8966a95b52b489b57079f1a4402b09c96711fa23dc3d987b12c2654644b385150f665c1c4b794e71eb223f451187b128a23e0c871818524aa07f47f75255a1c60614a8c87b32e0e25bca73945101920dec1a5834501c665327c1d537216a0decc0a9a711f0649540c2994d0ac620a44b780c928061bd42cb896b1ca66b9a92ad80b12d5584e4b693a73311438e3d695190f665c1c4b794e728a2032487180c91c724f2c11d82412c2607cc4b550e3a1c607cc4b550e3a1c6650c4ba84ad06f64952b09c96734ee25cc06488fb295a584cd7f89753286413c12b896aac2710c4b09949732e60de48f8825912d55146b83896f12ce145447e8a23105251447ec98c30dea68242b085a31e121a5477597692fc2184c7cb545192ce1ec43d98a2311fa20a4a28570792ce23f451187b30f62529441496ef1f1a514637a856127d2514434a593b8f5a2454393993a9ed71e6c2d38f6aad535aa44b35673b36e4394b395647a3861154828504987264a0482450fd832a43f2835c5e320d6591c4b452819e0a40b2b02c5e32afd5b1693196c52c0941864b790611306232494057d59d8a5f527e6d3bf29356286c508e28a7e317f430693f112cd626e2f190dab5f36be44b74f4f8df23d3a804d1c311a23c6c4b452c192ce1b9c2e892c11e1a4ab2b10d0a12c414746af698cb23a246327e9d3f72a754e5e417834aa21340948eb9844a67352d421f96c520f9) (q (ReplayFast.packedGroup 6 0xdec3749a37069e5cc4c0c8971315220bc4b985611e9a2464da4959d252247142eb8ee70d3e185caf796cab6ab2f3c5eb896b1e825b94d5c9b53977661a285bd1c5216d6d4673d9ab92ded4c864b88cd326416d3ebe990cb0ab6169ccc75233a466259ada6c37b0a3a4fb4880855512d662bc2cc5371857e0d5c9b852338bae48cada5d5172f8d529e1cd94a6b6933b1cda4576186f65e5cc25913f2ec16d267629adcb68f3e54a37896ab68b16a4d5b5b438bae5ffada0cdaf12d65494b8e989732714fde6738cd31906592c860931b1ac625d464b9723324233cc68496111efe53aca9d93f7311a328464596f701822fe2d9fc52124d96bde0679af6b22f3b1cc8b5b3d8baa59b2d9dcec50b41680e4bb883f3405547e4b989750ab615549c493992a3e59b2d9cd56f0d396cde7639768a1b3210c86c5b3582ce4232d99ceb11d6a6cc675c9288a8633e341bd9430b65f36bcca18dacb65b2c047ee8bbb17862f5ca4398ef334b632c9974ee792e23b9ccd24e41811265447209b12b6571d5c9af5b29a2e6155c3f187d09c3f387c71290c4b64f3a341a75b25a1265f42b40cb8112d24ccc97b9680b647455c7a6890aaf936b849cc585f87360e9cc2f8972a6834d044b65415a82a355ab41d6832bd616b4be954efb24253bcbe456a397ae39eac19c37b306537feca0991a9e2b43144b54fe997f225a44b394751fd261c478a8e7aa02340444b55273a4e6568493a8563105e1ba42cc4e039c0637fc0b69b18b33366644b84f479f2a4912d33da6712ed3d2e4ba8455295d543e5ca8b97321a543caac4f27abda5562d24c6e93491517e22e9a22a84b25bc16490b69d7f0b24cd65add8dd26b727cbc48b2f6565ce0608f8d21e14afe9b48917257d43ce879997312d53f662d4855b0b2d536e21f94dab2e74aa44ba901f074e3f340fb8f5f31313e0e9548975074e3d7c4b590f3203e3f347c158d786f6635a92ad3632975438e9b19a189f0707e4d0c4f21868249d472095f8a9b705d4a7b525192ce1b9cb8650f39d4e3aac7569369091643ccbeb4e2ba96a6732d6ac68132015d8e4178348acff25ac0f9967f04ae0decbb157e99bfe4df496f50f5abce43d2954c96f32b225c495497e912e60e6cd6a8f5f12d60decd53984f26f94aa6d6a8f5f30f64802bf4dad512de3d7cbf4896b35aa25bc7af8eab1d5a539c9af995109620decc3d920125520d2c9df8e2b05e21202bf4d7e930f64802bf4c9712fd2577cbc6548b905e0d5c89c513ba2666ada89bd03724e16b56d6a9137074e25bc4b48f5f32b225c44b584af227625b43409943291623dcb7e513b92e6122c9b68fcd03ee6262954cf5f31316b5689b896f35aa25ac0f999590e3a25c4d568972b5ab44dc4b584af03e66b54cb595df30296b56b4283f335a944de4b7896911a21ce44b5913703e64aa489d9136a5534aa492894daa55325bc39c884d2552577cc0a513b9e2e25bc4b59959291625c4c1c8972a26f25a489b896d328625bc39c884d11a21a0437496fd11ca23b447b8e29286a44ec9548f21328e5dd47ab513b9d563ab4a73513792de0deccac971b12e151469df9898b1f325b434093ceafd33d34bf452519f0a6b52715c3a712ea0ed44b78f5f08e211d4ca6920106f64d8c715834b063665641798970abdf4b9c41f95ef23694f767d198692bda623ac93d369324d52ae25b94aaae9325bc4689748ad931154b64535f8e3a4d7ab28cf790306259cb288968aa5f20a4bf655e99aea22bc6bb51bb888a46ea7c0cf812bd155064b782c92a815f16a0897792f8945a6b87916916dd5be614f84b907065be2999cb8126655ac6c9097c92ef35de4650597d812a3872a9cd1f32ecd4666c77947caaa71484aa94e27859203041bb8344a6ab25c42b089190a32144cbda504b842a1054825586b99064cfcc9091a530d55c4e4bb84b12e25653ec4b9722ad1325d414f83932d12653c8a0845326aa0e0c020809505920b9471382eb01e609441329198b07307ccaea594f811a25d425c8453053e0e4c9aa994f05920ddcc1c89712a6654e41bb832f064154e68cc9793240254e48b7997d256e20a4ced5199a92e10cab40d87129ba4bd2919c967117648cabe3d36321d15f3e9b194a8afc717f47bc9578b3133aa4755868b331163d68219684b2a7654cc7a984aa54725d495197e32f9d5c3eb8793812f8e5a0497e504f92da030412d904eb1036204c4659ebb3d625a273dcbbb1cf55706c3498ee9cf7615c5e79868aadb55b4c984e91a6d2245c8a8528b913a4e2480b855f25154d06ca196fab05348d49ea8f57271260a2acac9730e4656527c7d3ad2cd55056a9d8e931a0953869c094491fb953aea2394eb29c152c6834921eb47b61a4a248fa29c0315542c18598aad70984ab5568992ea114c92e544591765112901c96f240655029a1d373065a0cccb34528b92e2249c945538d92d24e34935514783ee451ac41c9671176620a7f7d2e7107e3fbc9a1896b12ee25bc164843333ae6b14cfb96891c0e25aab44d6891c026262b44d68912de0b24bc79a3d053252c40c597a9282a5ecc7c782d526823a4417d8e7b31fd5a264b7837d05925a24ae051eba3d6524aa36dabb2a494a7694e880d10123d5a792ce751e494d0e7f792e7268625b4a369a23286610cc4b394b5233220fc9738fef28da) (ReplayFast.packedGroup 6 0x4d8cc9081452096544c5eb8e2530d657ac9979881264161ae4b791cb324a320c7588eb32d66463473d98e330d56b7628e882927d66b7405798e0b68f4194da395fb12ce49b4d9b897122363e54d7b89730c8a0decc258167369625d435f896b30f65b54ab59363313259ac75d8ec513e26d141d9966724965284be493d29f3f0dec4b7972d05923afc14b978ea2170dec88d910ab66f4194da389732bf6259c4148927366d6bded7b9718b66f15840b386bf22363e541bd86450dd225acc19956b23f247fcbce8f67366d6d1eafd8967368e3b8cc3d9200b5bf0724d6f55fba4da191483286bd0d7e446c7ca86e90a3a57ec28e90650d7a1afc322911b1f2a0decc2586e91f3e02bc9f5897121c6531c4ba55fb92e657ec91989712dab0decb8d8167309625acc3d956b23f24d8cc4c955b07665b54bce94c4b0d7322c979986aa4570dec0b3817b1382657c9b1922b332e3d7c77497a8b69f35d46bb98f3369e229ca0d54c787360dec4b5987b304a12c4b359367298e02541bd97a92f1e45bc73490a106426bac1c1809506422774aab5aeb85de25c473f9720a98f62641a792a9270a3b8ca5a8ee9a13e3ba2871d5172c8a438a7cfd11b1f2a0deca37896aa0cb49b4641864517064c1c580902317165384aeb930b06f636146888f95223641944b38b6f28ea059cc929871245a4c447cf89771b5a531c7cf911b0c8a4194d75896702ce3e54374843f351625d4cf380c125223b049f0896b12e2259c1bd984b017e47cc78d844d02ce10fcce180af0dd255ac8fc993526c60d0c09593baa98f25cc6a88917298e03040578bf915da625cb258ef312ea358c896883f3406671c90d90431c6a25ac9b991f934ba6cd47eb8eeea98f446c1bd910a9de7059c81f896ab6933b044bb8973122e1ba42b0882936923f149a28611347e3bcc34a53bbaae640dc9dd94bf0922124cc289772b26b259c1bd984b017e47cc21f9384a7c325dc37498db2a323bccc8059e786f63e5488d946f12d53e7e88d8f9506f6612c7cf987b26c53e7e3228b83260e2c048118b8b29c2575c985926d190641944b3947516de6494c38922d26223e7c0608bf9312e592c88d8f9506f6612c0b39aeb369625d4cf386e9252202fc89f8ead19a6430476080af12e644b46a88d631b0a3444aad966727c2645c4b78c971f8a472cb91934532421844d1f8efb326a25cc4ba89172a06531ac9acdaf264262346508fe919153ab6760897310526d2439389271f8a4d143089a3f1d523ab47ae993526c6599a7cfd11b1f2a0deca37896aa33361a48cc510b9f2a51bc4b559e792ce059c88d8f9506f6612c32286e9294e4d8c7ae9b47018202bc1a192911d8268fc30893451f8a3d847638519258616844b88563297e42449bc9adeb68f446c1bd9b46b5d73e541bd8f8d28de25aa832d26d190619145c18b0120462e2ca7095d722363e541bd984b1b0a344483282c926c625bc64b951702f6472c4ba8d6335d625cc6a89675117644b44b88cd3219a679c1bd906522363e54c25987b26c5679e4bb8dad340620fccf39b4d2086442cce380c11c6a339c5fc8bbb1f3d6bae88d906535d6425c88d90651f2a0decc25987b26c5425eda6926d190619145c193071602408c5c594e12bae4c2c0608bf91fca565c1a1837b22363e54c2593632a2e25d484b89712e3643346d6897705a647cc164896f23963d746c28d1112d62f3ca36956b23f60514c4b845b089a1074a898bbb1c4a2f0c5eb97071d8e3e1c997849327ee4eec72e90692f015c1e060959712e243346d6897712ea25bc8e5851d0dd21684d2485632e0e409c84890f72e864fdada6c37b1f2a446ca37896aa6cf4efcd535aeb9f2a0dec7c6946f12d553d67ec9024a0cb0dec3228f950dd2446c832897729ea446cd7591c526ce446c7ca9b4d087e5d844b55367ad7e25baa7ac9730bae245c45d953529ea3e547c6946f12d553d6a7a91c5207e25aaa7ac9752f0220fcd01922124763d0c78b913312d651bcc199a492e0d5d861bd984b28de02fc8f99384a0972eec5e15b4da4da446c7ca906535d64714da6897706f6612c374896b28de60cc05f91f321493e1e4b88111021e61447c384a7209612449dd50a58a3a556cb3395e7322e429487a5097a7d66bdc05799b8b69b115486b5aeb9f2a0dec7c6946f12d54196936851d22363e541bd984b0c8a1ba4bc691c71ee26054aad80bf322e471494885992bce44fcda590650aaa4f84d758777369a4e9c4b78f1912e6529c84b526da2363e5415f926d12ce5d84a7a991f12e219144bb86e9239953d688d8f9506f6612c15f926d12ce5e5ca7a89752ec225dc22281670c8a1ba49b3926d12ce3e5488d979706f6612c8f99390a6cf25cc48b9367107e680c90d9043338e38d44b59373216e55ac8fc9067206a642c7aa8f8521363d84ab998ad29a553d6b1594f4a6cf0dec7c6946f12d549b693690b526ce3e54374911b2b2e6064773929131a6446c7ca896b06f6612ca3780bf23e64e42c69c973122e634c7559acab1a70afc1bd93a7336625c41ab834ea4db1ba44bb9a372e6225c44b9856123294d9e15f911b1f2a0decc2586bf26ce69e44b9926d0dd215848ca526db23e25c29b3c2bf06f64d9c05f818124da634c1a4974d12e220bc9f455ef8f66636a773c37b1f1a51bc4b55819857e)))) (q (q (ReplayFast.packedGroup 6 0x5e647f992b9277e599cd6e97a8a573446c85b80bb017e44fc25892b911da4f7aa01d8e51cf552de2aa9ab2ac2f12c47cf897112ea49b4374911b07365754c1c956103ee07e490892932726433cb0b94b711ca4aa49c793bf12ce599c9d385552806259c37490b732ca6d1a85bc37b28dd3d0eb28816724653e7e88d8f9eacb3358c4ba968b293a596277bc9750dd2259c28e88bb0bae3b247ab9b1d35ea4b9ccb25b0d9d863afcd865b319d626cc277dd1c311a25474cd19362b5532e2ca705b4ba2ce4d8ca535b4990b2217ccfa5add905e0d6cc8b9af51efa156c9e955679aea50dcc3c83b72dcd392e36590f7274d591e45b914aa50325d478d900912ea409c9409646b1db3c04c7655b9b3764e4cb5f5ad38d0225daa37c26128dd5a8e5e796a29e935c3c5e7896b35563d22c2dd46d2dc6625cc2d523d86f60254b4e572da32a6bba965d87136a5699e4bb83a7203549b6936868112ee25acab08f95223640141d99a669e932f5cd5c4f3fa5e63372c73d7fd328a639a9a3c55b356e3bac7e84ec38592517a7eac2c91fa9580e24596029d8f3b1c37480af2402645cd248f5d0eda65ac7a950dfb11a5252a9ac6e9127a244ca9a5517904a1e6c3bc4ef3905e0d6c87a4f6b90623daada3c51d135a02bcb9490f4b2cb259c28e86e92bbe4e14bd494b5105e0d6ccfe9964b33325c43d69998b2e325cc3939970a1233e340609290a46f4a847829298b16362c491b4e3baf5e48dada9cbcf17ae6d4cb7254efb29253ba793d925179e25ac5dd9b2d290e3c9cc345ab9adee6ae473d5b51979e6d444b55909a2fe39a4c8459cb9916672a91bd8d90b316aaec389aab25e95a8ec3896a29d8b61c4c725b3b9d8e6cea764cec91d8a48dad28c45d34a1383e1bd8e0f011603cc7048e3b212144beaf5912f356d50c67b8834501824a429ecc37b012a4f64a189290a5d30e8c9745a6786f625acc3d920128dd3f4ea8c9624b3975934b585b519776502cda859d9b3fa3d4aceacdad19a625c466d8cf533aa6764b088d531efe53acce58fd2a71f0e6c9b394a6a9b353649c7934d03de4d8a76dd0691fe141964bb951931b549b668886451f2a1ba488d837b309649b483295df1db651d40b39a67368e3ec405f80af1de61af4aad9517322e437c8328ec30c8a1ba4aef8edb34ce446cda38fb1015e0dec779955b322e3f149a38701268a250c7ca984b017e545c79f81671f3e44fc3c58785342a3d244ba897311ea23b449e9a2122764a827a4c9411e924b2a86fc9771b5a437c5b791cd12e2334cb9680c117f202bc1bd923d35a55cb64b7972d284a56e4a2f82971c96559a779d0652bbe3b0c76d9a67223619144b99b471f6202bc060816706f63e5437492911de6446c32290651db6699cda386e92bbe3ec40609291017e059c7ca837b30966b74da49b4b227e3ab44ba4ef392e23bcc76195df22363e541bd984b0c8a1ba47cf9b4b2ab61e2c3c2875712ea645cadb8fc5268a1844d549a3f1df63bdc94c90ab1e866bca779c9771de6245c4ba995734061fbc82199c730fa25ac85b93732ad647e43c590672f3a3d547c297731ec2547ad54c51d355265b2da3d5df1f1a5e32d33cedb20ca577c1bd843f1dc64e141cf920106893b6e8328ec322363b6acb2daa929cd5c6eb22995e9db7259c28e95df06f63e54374955b1db6577c1bd955b12ce14747ca984b0dd25c6c1bd8f70ae376b744b883452e3602fcbd891f30aaa4e14a5a99fd29ce3d4ccb2896e9db725cc91986bd0d76180cd6e89712e365ec42aa8edb29ce3e7cd335065a4da446c7ca837b3096344432286e920ca1afc35e86c317f26d1c4bb8dad209651d40b3910b2096059cda389770c8a419435f911b1f2a0decc2586e9087e3b8cda691cd12e25c6cc7a80bf240247ccce1812b35be3c6c9c2844d06864eecab5896ab1eb0dec88d8f9528de25aa885d0df16de47344b88cd32e36442c05f951731ea25cc4ba912d1ac6320c3228b83260e2c048118b8b29c2575c9858fe5324a61c491698972c962bb46a8837b1b0a1ba4d698f5d247a3ac47598ec70a4a645c8c69a492e524d647a982c926be3bbac7ac96f2e5a0b24adc945f052e392cbc7523d990619145c193071602408c5c594e12bae4c2c7f2992530e248b4c4b90cd12d625cc4ba883f1b0a19147ca911b2ad605149d69b45247a64e49c4902d19cd6b4e4ba911b1f2a0decc2586e926c64804aad991712d625cc1bd956b368a688494493892e66599c3cc87331f4a6b4c73587e531e9545ea8b962b26c6439a86fc973122e0dec3228f950dd2446cd6e85d7117625c4bff8ec903a25c6c86f8975344264bcd5b53bba77625c2da6d0652096059c88d8f950c8a0decc258ee3087e1afc3749add369a02fc057920123e6670c78d9385089a0d0c4b5951392e210fc1bd956b028a544c0c99379290652fc7c39772a097419435e86bf22363e541bd984b0dd2259c919851d12e66b744b8904b030247cc915504b86f6419488d8f9524da1afc4b39add12e25c6c37486bd2466354c4b99b4712ee36b43618bf91a22412cda6586ba6c6435a825d11b1f2a0decc2580bf23e6259cd6e8cd3190619145c193071602408c5c594e12bae4c2c7f296bf12de472c64b931721822bb44b890cd16da3614374896b179e51b4ab5903f312e6d146b190a52e46) (q (ReplayFast.packedGroup 6 0x6d3e28e9b4f2fa61e7c2d69282ae570d14b9593849f8f25c48668cd31a2261c491698972e4664846798d092c223dfc882953b2a1262346508c8b1776500a8f4c971219a334c6889871245a625cb2590c1263657dc9949723324233cc68496112b7635b46be91a921aa3fb48f48fc71af235a46ab953b2a1262346508c8b1776500ad86c2c936194ba61bd851d07361ba4aad92e90b3225bc7c1855532ca4e947a94e4192ee0dec72090bb12d661ec95294509c830dec4bb8e412ac24f34b979a9112d60ecc1cd89b52f3a0254258907f24024914c37915106963a2c15382f11d1a4cda720c37b12ee1ba472091b7315268dc15f80bf017625c4bd4913f0ac220bcc01859d12d641fc73f976910365c84392973112e539061bd897712d6025413084b11c8225dc4b5987b2f3a25bc8e58c972f72320c6b189751b5e344498186e917f2339c9f5897119a64334c1289731aa244b46c2985b32f22e2c5c185fd21e218e4da152e9a5d23afcbc757b99906358c4ba837b12ee36bc6889303239e1ba45fc8b6f2e1e6aec9858fe512d661eca36809509625ee4bce9897229e25cc6a8964b225a36147779aef339238dc8028f55076600fc90090b69c833e347b88e4123aa4efcce457b986f625dcbae97b9277e3dc2bdcc97709620dec1309189012a259c0b3839b2f7210fcc12975d256e25c49df9369364e1584be097a9326239dcb34579d85924d24bc750678e4a4592c28cb0131c55d1eba3896ead3f5bdc97b915db1963896da3932ea7873bac9e1508d9e9a6332728c45d00920e0c1308e51211a55ac712915cad6751ecb59969eb2c761eccb1535b99ce4d6a9e0c3cb07764ada71bc08d1c6e4f029add35b2ef233caa4acce7263e4c6c67990cd19a2672abbcd3132ef252528acd15920de6142da3cb130b5e2c42b11c8292c46600ac68ce8b042a0864c6857cb979e325c4b78ce72d4661a464597cb19425254679935ab21f02541bd990eaeb70dec04a8261346a5d6c7c69772b51b6a3497953df9aa6616ad6ed62f28c220bc28e90f4ae8f4094ba38f569eef00fc0878f76a5732c4c58898cb0b5e619ac28d92b1c8958be1bd962eac032e0c97e4ec9992e25bcca48ec8acb3354cb2c5961b2c23edaaabc4b9053e555a782c96f1ffa4a8494c8f05340d4eee4b798a330fa453c3b4876b1eaa3d94d0390251f1a3f64afc5033aff240caa89d7f90d31628e8158ffd070e628ac6bc0af31ad3bee2aa8e3ab47f16bca625941991a3284ca056eb86f65baab78d5092de14d165f29b1117c53e067578eb12d15382e7048e0b1f0142661c99390b0b325c480b8fc4b63f25dc41f9b1eb39b25d4ce68393078e56c2764d1cb3241383e22a83931e3563ae6a88ce7219a63aacbcd9792e1d4296214973321ae4b9cd7a569fad3e5562d3cdabb2a4a6802aded0c133964c74afb95bcb09358446d79848b4a30ae4d284ec7a5ee5a8a938c6e71176175c9cd5abda74e6af2c8bc4a309013f162ac87af2a354e6eb36939b22695766c7192f2a3f35ff4a9b594fb2425904ca75623ac464f4e38d9536ac070e54b014eada2363ab47c690b712d553864bb89352d813b06aef875729ce4e149d385cb296a10fca7f58afb40a5afaaa3d38927413dde12d80c11eed3ab6756896aab7324643d687d09d5b3ab4adc89770d0249b4374911b216e6a5cbcc954727d662ba756d5b912ea49b4374911b216e6a5c05d80bf27d644fc4b393cd02ce6d2caa3863f1d5962be31f91cca74325cc42193a0ab73446cadc8f8d216e25aa7c7c977107e3e3aa37c72310e93e3e8349b1eab7356e44b55617857e647aadcd5b9192e2c0481191cf06f61ba4936961712ee1a044b893931b0a3e3c8e58dad1ac625d488d946f315e55ac13080c12a8e2bb4da28bf91d8218fc6888b8317165384d5d930b27a651d48fc99c312e63544d98912d122e20fc81295d916de6494c38922d312e4c3c98b8fc51d663d8428c99173676463481b882f2ab64d6493895df057e0b4477790a11d8e1dea9e9d11b06f662bcab59b452c2e25dc4ba86e912ce4f4c6698f8f239656e464b8b0120461ba4936961712ee1a0488d837b28de551c31f8b8317165384d5d8967315e2bb45b69925355648b48e7930b01822fe4c4b930f262e430428e8d112ad66d1405f80bb04c225c49c98d851b5a358c4ba9a7923e6320ccb29723214a64841a18e0f1776527476494fb30b26392764dab919163284c4693211aa6245c45d85d722f63b2484c53d392e6245c41f88bb0bae3b249e94fc592e63b047e29389268a59b430885cf347d57664b989171d821ba430186150c32576477d94cab38709848fc837b28de02fc05d956b315e10fc77191f3270a10c4ce192010686113409595132775426684c9b1cab730dec374926d2c2e25dc3408971272625d488d82c908ba423cadc96012e66645cd10896b368a55aa77bc3772f930b241a24f8fac2e25dc340926d0dd225ac4b78fb72a8e18fc7c75617a236585c7c690b712d5585eb0b896a9df71554d9d4f9f8aaa56aab0bc6e92c2e25cc2588f9f12e225d4936911b216e0984962837b017602fcab59189227e6d149e6924b2a8e3b04d1b8efb107e4e64be48e07256e692477b9363090a12248c098509df725c437489751f3e585c4b98f43223642dc05d80bf227e4f349258efb24da) (ReplayFast.packedGroup 6 0x5c3ca3698972dc66aec4b3947512d602541bd86e92e5e25cc7a18975225a390448b8d511906358c3408d1119ce66c47f1896b12e6245c34099b115da4c0c5b7970f2dc6320ca3698972c96259ca3a809506f62c044ba912d107e35446b199290e4e48bcd91831b329624c4496908d327a36b4b148fdf1eba5a8ccb08eee9fc725c466990cd30fa453c9b98fe312de325c8e58d85327236b49a0960123d1633604a837b122e20fc34086e9325247348499519319a6544914904306353f8e1308e410dd23edc7f1918a9ddf3614777572fae5e14744b58c831ac625d47208d1126061ba45fc8ce716020dec13093d916da5c3c9748d851f9e59acc578ee112dd59ae4b88cd3219a65944b78c97239659ac7c69b2f272e1b2c7df991124660d641a98fd91aa63f54c2d566b92e243346738cd315da4c0c5b6970f28da625cb91992119e63424b71964b21824c6c68896111efe36144b586e92cd636b4882953b2a1262346508c8b1e924bf47ef8b83162257b47e5970d368a5962974cbf915da4c0c9ec8b6d2e1e5b8c641946d312e592c4b58b012e5e2f3c6b189751c821a046888ce72b2e607c4b88cd3219a430498d996512de325c8e597231b0a64846798d092c223dfc9748f8d365e68d4a75953b177654245e1988d17ae32846458f492dee38947ef52e99c8225d4b97896b0d02565cc0f8971219a339ccb2896f2396334c6418bf915da4c0c9ec8b6d2e1e51b4c4b8c972e4664846798d092dc6592c860931b1a2258447bf8d8516023ab4374910d240e2e0c97e8f4919163284c4695092a7644146d6839b26ce4ba27ead49d2f264382b35c51d1d5a25d4374839b11ea4d9c974906b2c6d4f661bd972f0a3a25ac6418ead12ea39043748aed17f251d40b3843f1b0a4f6449f893d2cd63f54c1e91cb192e3b844b8938f2e5636b4aef99c31f1a4e5c35f99111fb23f1c5c190b1345a54dc39c99471ffa4b843cc99a09f8f25c48668ce719a64c0c8e78bbb264e4c2c7f2931721824c6c5808d6312ea34445c599791f8e4bdc58985892d06465c9ef59c39c8225d4b97837b12d64f64b358167087e1ba4c1e8ee112e243346738cd323963f5464b8bf919062bb498191cf2e562eec993930b1fca4c5c860931b271e36b449e893f1b0a2c045e78ead1ac63444ce198f90bfa18e437c9b43369e354cafb985b282e65e4add8fe72c22632cda38d09265e653c67959c392ea0dec4b5966b02ce1ba43408ee112e243346738cd323963f5464b8c8315da4c0c8e78bbb264e4c2c7f2931721824c6caef938f1b5a3614a3a8b010a3a358c6888b8333862e2c01f99791f8e4bdc5898b112bda6d1cda280ed30f20d2cc2d882f1aa641c448b917b1176507c3539114b3431784cd04ee18a3a1ba42b0992932b2444c7708f52a7b31ba4720868112ea25acb97843f1b0a059c1bd851d19063ab46888aed17f2565c9ec94512396607c4b8938f1b5a612c7c68583272e697cc889249204e577c7ec8b8320e24d5c8589a2d0df6190c37c95370e72651c7fe91032155607e28e88292b3a650cc0f5103a2061e6c8dc9434a49325acd1a8971219a334c4ba9451192e51d45808bcf1ac64c0c6738b8b32f251b4b719897262e5c8c8609921263633cc68496111efe53aca9d9509311a328464596a325ee6d1c99796f717ae2eec5e1584b9c8225d4b97896b0d02565cc0f8971219a334c6d69451192e1ba421f93d923963614a3a8b01179e320c6b18d1115da4c0c5fc8ce7240e2e0c5c5997928da5b8cc4b93172e464304c90931b19e63424b088f7f29d654eca84988d1942322cb5192f731966d1c99796f717ae2eec5e1581f8ac23b84832572f97f22bb49818b6f2e1e5b8c641946d312e592cd5d896702ce51d45e7896b1c8234446738b012cd6472c7ea8c972e465044b978d85303e24f449f89672cd609841bd843f02ce3ab44ba86810dd2158448c8829325265648e69a2d3096494c29097c12226165c7c686bf0d9654dc81399110bc649242d485b10b6616bc87d8f56b03f25c466990cd271e648498d8dad19e63f1c6848fdf17765844c659b4717863dfc882932f17ae54ecb7b981eae5f25ac4b3966b23962fe4576930316de5c3cb718c8328da625cb258e411faa325cb9194111602059ca3a8d630d0234443748ce72e5e25c466990cd32424c6c6798d092c223dfc6c2938f1b5a4414a9d9509311a328464596a325fa3f7c5c18b132bda632cb7d85890b1a162cc3c985b1aa6467cb3e581fb03e5422c25c37b087e059c0d981b121ae10c4c2582d323e53f3e25b91889e273c4c8dc572f9c8225d44b589671faa02541bd843f02ce1a042b08919325260f4b978f8d3286160c85b902722ae6b34ce3986f1dae0a9c9b98fcf1c26494ab97ce4112d6259cb3589751faa64a437485612eb63614414891923962fe49818b6f2e1e5b8c641946d312e592c64b9723282210fc0b394750d023444673920723fe600cbe08b8330ce494c97e931b2d46322c650988d26b658447bf972f123202541bd81670d024de49c7831b2bde409cd66572f99a2336c6778d052a7644146d68f4d2f553f560b396beacd710fc4b7966b073e3f52a28c43f04c20dec0b3845d00923edcc2580bf23e610c29ecc96f2cd61174024839f275a684c9ec587bb3be507acb2c45d059258f4bc7817b21ad))) (q (ReplayFast.packedGroup 6 0x52d421f94fe9f6b25bc7da9202a3e312cc8f855cd8c0a57327dac0911f6969d6d3a8f54b49b54dc9f5556b9ff25d1abbec97312d65ce6b898e409eef259c0608f7704b60decad097391ea95686045810901ed691e1319a46ad930e4c25c8295080e5b22ce2c7330f323e929b3c97106b60e6c24595d526ce07dc1a799c526f60a0418895a0a95b4c1c9858bbb1f155fa61da97e89f9f20a4a9b8f58aa1702bc1bd950b12e2040413097192f1a4f2c7e7835f01a64efc16892d532be52b2720ce4112d602bc04a8261362603749205923990625bc64b91cb324545ee35993b523995cbe4ba99590d021584a9b8829331e0414afc809722e64e9c81394e71d5a59eabfdd6772ff53b06645989eae5725dc9df975ca8c302bca30560ba5ce582a720ce410d021ba4b9589731d825cbccc98970ae5f3b04720972b12e6245c1bd972f08aa1a044b584b90296098404a92a522f6533ca8397f9007e63ecbbe956aaa8325cc2eb89170dd222ecd2a99fd29954fb641783570eae4fb2760d72b12e63904760972f2a8211544b39a4d2396320c6c28b6f2e1e059cb958d5112e60dec688930317f2339c86696ff2aae3e34cdd9a5f1f7e325c1a9896b27b612e40a5953304c20254aaa9a35277e3f6cb7092432d6e36b4669821131a2616c89e8d6507d210c2aabc37b2e5e5bfc866954108aa39044b39a4d2396320c6c28b6f2e1e5cac4b989171aa21a0468893030dd22fe4673896b0972052caab8261012a5554a6798d5192e5204cd495071f4236b488d803f2ff25bacb5b9a090d326afc7b28cd30aaa173cbbb985b29ce42647fe4ec192e25efcc9497fd2a3142664688d64a71b25c44b997bf32525ff4a8c572bae5e550422a8e410d021ba41c9972b271a426478d851d1d822bb4981972f072611549c68f1b16da5c3cb9590990a3a55048e58c831b0a66c4a448d65211234443748bf919ce4334cb28c9727261b2c823923319a6354c7c1837b2dfe4c0c8e7970f35764c2c7f28b0119ce69ccb2a955931963f7c8f44f839b5a616a9c9d72b271a659464b90cd15da5cbc1c984551c823c6c5b6970f2a8242648e58c831b0a66c4a448d65211234449818bf919ce4fac9c98cd31c563e0c6d6896b30b612e4ce68d529d8325c42b089193252444c9f588292fae3b0436585cb31863eecb3996a89f07325c1bd96ff2132320c98191cf0726115478d8b6d2e1e6aec9858fe50a3a55048e58d8521122c046739a732caa3e0c472955931963f7c8f48d5335966a4a9c6d38d0b065cac72086812b2e1ba4c0f972f0726115478d938d1f1a66c4a44954106f6390434096ff1f7e20bc78b837b08aa060cb8d98bb0122654cc788fb51c3252ba78bda8b296a4ce4cfe95371e323c5c9de96eb346a25aac0fc9710ac22464414961d2a51411e7df882f0726115478d954106f60bd496480912e366a2ca5a99fd208e54da9c6d72f2e56390434086e9270e481cd45843b27d625c49c6896ab3635cacb9783932a820dec22a8e410dd266c47c685850b06409cc0f90990d963c6c76093bb0b060e4caa084551e361ba49198f8d06f665644b896ff34be3efc9cb8f292e36108404892c905de0bc48209a3512d54eeea9b963733fa25ac77088830972555c04a90b7346a25c488d93bab03f3904b97972b33623e342c2839306f625ac25c814b2a66098404a9911346a58cca83981f2282399c4b896e11f7e4b24c688e5906a60bbc17894969e530e4caa08ec10a3a115478d837b0dd26a2c7158f29213e3b547ab896b1fb26442a4bd49707b166c6720972b33625cbc374851d27d625c49c98e2b319a17f4cc298f8b19b4fac4b89a8b08764e344b55393ac8a0e4c1bd86810dd205ec9c98f432e3648047ca809131e20d141a592c9206e108417782f11cb54e361bd8455029654cc04a938d25915caeb978e0f12cd66c6707972fae5e0afccd8991f12e166c6720972f336225d434086e92e5625cccc9896b319a25cab95c37b057e10f4d0f972ab3635cbc15f99b1323e25c2cd8c37b2e5e25d472086810dd2158448c8829325225ac04a981f3362259c0b385610dd25d6c04a992912320dec15f8681087a5cc4af78f2f36466b34ce3831b2e6e3e347df8ed705ae4dcc92959b192e620fccd8922f36460c6c498908d2bde4194cd9997127421dcc8998596ae6f20a42b086e92b3a5f04c0187712e6e5c7ec49971eae5f3904b978973122e25d441f8ead0d02344457693030dd22fe46738b011fc659d428e85d71176565491d897119a6540ca9a8899219a46347f3997928da5b8cc4b9b25127e361489999390592423cbd794c4b27325bcc9c9b2f298a49c4bdd882522216c965fc8aed26062c04720972f12e6245c4ba883f1fc6565445d9503231a3f9ccbc96e319066aecb3a897133561c744b58261012a0dec3748f43225a35446b1868119ce66c4d92987d229e2e0c72894252ab24bdc64b91cb1b0a47a27f1cb010dd25cbc4b98f4312ea44b4720883f1aa225ac6418d631a222bb49818bf919ce259c5b794752e1e6aeca3696e3312e3f8c49f893d1b0a63344b88cd3219a4c54981970f2dc651b4c4b964b218236145808973122e25ac4ba845d32c60b24b9990a51b5a540c8c698eb1fbe5a8cce5531592de325cc9c91cb1b5a23b47f991e925fa3f7c5c1931516253f8e5fc930316de) (q (ReplayFast.packedGroup 6 0xe9c4bb839307520eac2b0938d2f825b3cb17809105ea4b22737ce411cde25d4d188971321e59d44b380b733165324bc4896ab21f3ddc1cf839d1c8239bc05b817d12d6643ccff9ae69cdf39bcd1889710ac256844b9919712ea5684d188e411cde259cd30897312e21584374992910525dcca97980f300654647769546ab4339bcd18897112ea5684ccd8ee112dd56861bd8e4104b63ddc4f080c1346225c42b086e91cde2464340817d12ce698441497c12ee6600cab695a126e63d9cbb45a319cde25d47bb92e71c8268c4d6694d912de25cc2eb89170dce1a0485a962f01820dec4178345117659b428e95df2a06225c7799517308a1b44ca1976f0d4645f2d66d461346239040608faf0a3a25ac713896f1d5a3ddc1cf839d0dce39bc340897525ce68d4d73990f2c5e02541bd945d105e0d14b4e994d1fb2577c2b182f320e216642cb831b22d61b442d885af0b666b348dc88cd246e4b82a6cc0c11ded68c6d1889731c82259c4b594d904aa698473789751eee4b9c7db90b52c5e52ac04a80c106f625bc1a98359105e597cd8991f733160d14da2945d2bbe108cd98969d352a40947ab950527121ccc7c28e2930ea6134253831ab46339044b3896b0dd269847bb80c13461493648c9944b4630e7c1ce89e112ce53640be9a35321e58bca55809506f651748f9835306b220bc1a28e05314e5af4211856305e61664ba2831b0a42129cd188981249a39ccd4c56b5b68e6cb27dbc0c11f6d39be4bb896b096259fc7204e739ce639bad9ec97327126cf4812538baeee40aa7bbcf7727165ad434092212c3225c2910d2211c8203047d75221a4425184a5b52219eee4e2cb5a9a7712e152de7bb938b11765ad448b86810bae1b9ca5b8e4102fa14749109541244211549c58e4102fa439c218819d2336416411492cea337488472090e705a2466c4b55541aa826b0cd6293e70b061554d248ed112de577cd4e869f1dd6507a910cf77271622ecb5a89170d02175c37394b712ea20fc910871d27863904060938b12ea3b0c4b78e4134c252dcb3a89711eee22ecb5a89172a061b9cd6e53c3b3fa5504a9b855534924f0c34f5add86f66b74aef8344ad6b3904aae896aa7174e2c37496b512d645344b790ed1c8209540be8f7712ea1154cba96090d024afc4b394b70452583c7ae92df2aca55c42aa94cb1cc64ddc218538bad6a25ac8768e4112ea259c8cdc14b0972095422a817d27ce10c4169945d233608dc049819927164d8acbad4b508615826b5a89751c82259cb0490e6ad6b259c72096b51c820304cc5837b32ea259cd30896b35ce3edc85b984f22365e24d91896f1c8252dc7bb817d368a6cc4b17882f2ad56c8eaef8344b3170b44d8353c181825bbacbace412aba25aaab5da952ad66112a5bd4b71eee65d49e09a7712e152de72094b712ea05f4d368966a78339047bb94b712ea25dc25684552c124f04cc554b79eee65d44b88927296e39040609b230d9e1b2435b896b2e7220fc9b589670bae22ec7669828b64739044b58e2712de3ddccba8971124e5ce4340883f36466954720896b296e03049b55a5592ce1b9c2eb944534aa21fc86d96a4b2eb5184a5b5233886e113421854b78dd239047bb94b734c21b3491954b79eee39044b59713296e65d47208e2712de1ba40608f77212a5df4a548e40aefb259c45d851d2722166483e85550e3a6acaa5bc9712f7e64a4bfe9518b2eb25ac7208f772e26245c3408e2712de1ba4060997512ce14741bd834b105e4fb4a5b8598b2eb0afc16882d328ba577cb89976726c644c42b18f092cfa5ddc431886733e93dde72080c11eee25ac720817d35ce6a5c02299fe9eef3ddc1bd8f711c823ddc4b980c112d665d4d3089671c4e25bcbbe96911c823ddc4b9896b1c4e69844b3858301820afcd73825506f669c485b804528ba598473294ab012a1b340be93971cfa3efc7948359234e092c84e986f094e479ab48cee112e13dde7208f7712ea5a4416993e6ad2339044b9896b1eee25d48769691097256c4202814b28021154d23825501825174b308e3928855a467208973018225ac7bb897508aa12e40a594012b625a44876825502fa37f49f5851d12e24f9c169945d2cc26a2c21d83c3078a49cc1889757062639841074dfd9c8225cc4ba817d34da259acbac975097244748769a3535ce42dc04a9975008a38fca2e8dfca6d74dacd0894a89eef39040608f7712d605f4d739a97008a67fe1bd834524820b4406c99fead4b2464cac96a51ea53dde374977d0d0225cc720817d1eee3dbcbbe89731eee4e44720893d127e1ba44b58e2712de1a0406098849edf25c448c93eb0ac247344b397c1087e3c6c0d9956cb10b09544b9817d346a6b9c85b80952c5e52ac1bd80451cfa20bc1ac8345310a577c168896728ba1474b3094c520e2399488a8f6f23cd3dde3748e4112e65df4340817d1eee25cc4b58e4130721ba4bbe8681018205f4d1a9ae7216e58bc1bd911b008a20bc1a295df05a2517491e97910d02636caf7915732523c7abc8d88512ce4e9428e94c50b3204242b18555329a409cbc89687210a3d527bbc97112324fac2b0882923fe259cbe09803087e3df47b38f76b10b0b44a2e837b12e610fcbb38f51329a57fc2b182fd05e60c04c0b8e5b310a5d12a55c45b295566a601f99a8a9ff) (ReplayFast.packedGroup 6 0x10c2967d8ef20b3648c7608cdb2a05622ec659b47311550566be912d28296746a64944733a15506aa08974a33756ec996912d1ac955066b2919ca96f46347d155f5a11257d2910c37b06896a666a9897312ea3594844976e9ce75f4cd2b88250b356cc68138894a3ef0e7c9b1837b068952ae7c292a29f6f25bc39e88d10a4e651c87595df29c94b862d990f8a46f4c7485f95f736055dbe88e8970aa074334d4b5169a60645a2d66d5d72a494dce66d96a31d813b866689922ab43339c86695a0a68735944ba89731aa642249a15911992e320cb918ec126e160ce97f8feca0f34c74c4695f720f160dea018ec0a0f34ca466d91a1322a41e29d1d9411d81682e99694d5234235d46bb8fed0836682c97f56d192da07bcb685371991652549ad95c4ab434c6cad05079a0f258449b852c1a3424b02aa8d61128b75d4caa3d31d217e57dc6ab932d1ad235fcaa3519da65a4672bacd2f52ded627e64b972312de472ca08897512e642246a98d65313e5062a24d4492e1d5e1ebc3988b2eb148cec6b950a9d0b5d4c8968e40aeff619ca1751c192ea052c25791c1256a5dfaa0cd9491916525465095f7311a4ca49ad9418ad4b4bcc9765313a3964c4a91ad1cb282139069948e40a82b35944ba8d7d1afe35d46bb94771ad21044a0a50d59aa64352ad0d5f72b415cbe4bb892f361d514e2b18f08b4173a4cd1857fb8b965aa288ed0cd31e34c74c8a932531e167468d099d0a5834b0483c5a97a63a6454ae25449a8926bb2aa3d46b2a8d542ea7d8fec9f0333bc7c098609fcf3f74a248fe6b0a74c6cc9095f7285e4ca4b089852a1ab355c86a5849a63650bcafb98489c8351ac6be9547aa8e3fb29bfc2d1277e4dfacb4c96b32d23904057837b06895356996983a9c833904a6a950b352e44744b38973087e059c4bb97fb34154476a6a8973015e542c1c3911d1eee25bc7208977126a6a5c34096c1109e514c707972ea8a71b9c88e8e4112ee3ddc3408935352e5b04427896f28a6174491a5453aa163ddc4b79a0b06be02bc96c82bf1c8225dcd4b87ad1232577c16883870d02447449a96c1258a60ac973873d12d653544b9902521925ae4a1d851b28a64284b5295650c363a149198261015e657cc7d808f2236516cafc5233a4663fe421895511ff95a967208977352e1a043739900a46b48d430296a4b52f4b144b85b039aae511c9c6948f26574684995550b9eee44747208977126a1a044b5950b2d826c3c3d6891925ce24fc49e9b030dce4b14c1595df12de6a5c88d93a322be60dc8125b039c8225dc7bb911d126a542c34096c125ce25bc39e896b04c253544b989671e366c0cc19550ba58a25c29b8d75326e1390672094d512e602bc4b5939506f6542cc884e41a9aa25cc4b580af1c815066a35961128323fb2a78d4f129f5551e8d494faa8335064a7d55a1a85e63c2aa8c45b22365542bc4d2ff1fd943566a98973271a523c8d494fb1fda4354c87d32d2b7642246b15a31a17e46a46ab948eaaa7355c9c655c992ea11541c995c912ea0e4c16882d336015726ae48432a23b53544b9897508aa0e4c88e896aa213325c4b791cb262d57264ba8455072625dc8e083c32f654476a44911cb1e34ca4b0891a12ea6674683c93719afa4b02ae2d5f72c224d0e9949753307746846be932b9fda4b068d492fea46b259c91a89f32581511ea23932aa993511c6b755bbab764caa9c6d5bb1add3ed667a8d0aa63f33cc98f530d99e6342a8e7d1cf26194c1e983930ca617473c98555fda60e4c2a8d0cdad23414c066d69300a5ff36b497f546b9b5e4682c6bcdaf260153ee6d792feb10720bc1a55b3db67a25ca779c3571de567fe4d299feaaa326a4aa85485884669141a24e999d325212c51d4553145392e3628e4a9e4f2c04793585fa5ce617a945d28b12e14fe637393f8a2f74e9c8bd572daac25cb2b19d63312d54d564f89354a96352c44bb4fcd874e3f32af0c67f2bc1691e25b9a46b4db059cd365aab9fba6aaa7e2cfc512e16d0e37a9b42aa5f54bc4b84ea39d46620ac0ed81d12d96626cc4896cb5973aacd6558c79d52631aae6c5852b996c2e25b9b0aa28f451c4b552f5a5ea53eab02d60512e953bea778ec8a5eb5c3c97a511d812a4474c6b548d9afa46a46ab90d5291a51aa720d72b2f194e061bd95f8ae6b5cd4b514fe79fce4e028f8d0c126393b066418ec09cdf034c07b54d59eee4b147875b3d8f3e457cd9e855b1fa156f628e905eb3e73e14cf95409a81249aa990d5df2f515b9eb739140a54f22d4953540992ce146ca045683ac0a6a6aaf0c5832bc1695ed2b85a72d05627e4b791cb192e5c8ca088d6512e642246a98daf1916627cbbc932123b256f4a6a8cd09f2f3e5c4bb5a3f8a3268fa7bbcf771cde0e4c4b991f10bae1b9c1d58e41075257f412d8fb5074e25dc340891725ce0dec9c691f11eee39bc1d38977072669dc4b9538d92e2585c1a2962f2bbe20bc45d9a95273547c672089671eee39bc1d583a92bfa096c22a837b23e24e34a64983b2c5602449649b1306f6259c0be91c72c5e107c1af80d5268657129c6c37b1c82259cd308f771cde0eac1d495fd04b63ed41c9897302fa4e344b89371068a58bcaef841f26c620bcce898f101226d14964903705e63d94ae491090442554a9c6c6e906f63904d308f771cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f041d983b52bbe62629e0c96b358e42e4981896917065124a368bcf1e8a582c4b98d8530a64f044b59815113a1754973966d26d25c92c0ac96f1d5a25ccc0a9a950f3e20bc815966525b20b447039200b02b3ab44b9981524122bb4981944917762f0c5eb8c9712de472c6419abb26164c4498b8f0f1d6e4634ae38b0125ee3d04d1e972331de50446458ec12ef24c74b248cd319b63444c745649b252249c39397fd2c9160564b9896f1eae41143ee99c4a7836b044b55853a17625d2b05d60b2eba25aab05cf45217225bc7bb916926066aec4b9960b2a4a334c85d89751b0a44b46b18d512616339c8e58c971906614cb0593c112e1614e5fc8fe5262e4304c4b97231a22614a9e0d62f27820bc4ca8896aac173d147bb8969217225bc4b990bb12ea424c731960b2bbe1d5cb8898152fa1582e7a28f77170225cc85c896f33222dbc97e856112d242ec4ba8d852126358cb1a930322d26aec98586e92396325c64196232c161ba44b785611eee25a44b990bb12ea424cb1180c106f64fcc9e0830306954fce4148561301e25acd13989332a1582e5fc8fe5262e2c04cca922d312e582c4b5995105f25c92b05c973124e1c9c8968d5119ce33448608d11324661244b5912b2c1640129e0d72512d54a7eda393589e8b3d144b6971312d5413e4148aed2fe653745898b110ba2394a7a2c9731e8a259cb1a9ab11ef2413c4b44f45b1be25aa8ebd0cd1f9151fe67390cd28fd42e685c91d71e8a4a7c9e086810dd24fcc74b82c92ca25ebc94853c1a1724a7c4b98f4527825ab4ceb8974a7834a7c7a28f77278225a28ebc96733764faab03cef12c0d4a7e164896b1c0e40141d998989e8b3d1485c929f12cd3d16c6f896aa70f5944af2529fa7d63e34b7755b98e4256e2c18d8312509665657691692d0261c488ccb13162257b42d4988eb2f72f5cc5253e3a25a25ca949d5f719b63a14b589610a17325c44b590b925260df485c82c927c61a04c5e53e392d60df41648345017e02ec89f9004a5275cfcb1a95d512e54f0637499bb27825beab9cc4850946454285cc96b059225a422e90b906fa604c02497290dd266ec7bb86812e72471494993e3331a65ec4ba9119332a4a6494f93872e663d144b9953535e5645e2429916a17325a422e896b059225c485c8973275a604c3748f4308520eccbc74f9b92d2098402499951f354ffe28c93ff27ae475ac5ed7a51ee25bf2b1ad63512cd6ac6d5889669bff2bb4c468dff317a638ad2adb45347e3d5acd4d5f51aa169669769a58ad634334c8a531da19a4c72a78d8d9308954be4b88f4d2a5d69960b38ee3087e529cd3282d329e1554632b85d30bfa5ffa7dacd6312de472cc9092f325da3ed48669550a67f4cfcb585a4788b6691a704ce0933514c4ec019016b2833234ca09312b05368c48449236a2e71eb4345858322e53b3634587b7244948de6a9923712e54f9eaef93e6a6d7334c66d8d11352d6746aef8344a96f0e6cbd94f9bb5a23e6ad6ccec12dd95bc6866931d3461523ea478ec12de1621ea779886a70f4e1cb5f4e0b99de382cc30585392e2334c8669852a2ef35d46bb917730f2105c0859ad89fbb3f745e18aed17ae5bdcc2b9345296d5f261be97c8a5834c9c98552e196262c448c685b125c1447666989711aa625cc88e8d771156106c749931d2bee354c4b9991525da584485f97531aae523e996948f2581621e645942f19425844c46988733a15ce616493dcaad7354cb0897532bee25ccae29a0b1d6a527276fcedf2d516c8ed2086372295613e16493dd81820df41a2545b86fa48041a259dd8082043ccee5905b20a3872a78cf8534c54f4ec659304a51b1bbc4b8928d27a6579ab23d08b2c8e260aaa3c7ad2e016b7637d86f923915236add975329196b660868980a5bf2e0496f8968a9bb2e044b4896716de4bf4a6e59d1a63a42fcafb99d0b01b3ed4b088d5312e6358ca818d752ea66034d0558bd96262c44af685a931793ea64b4912b22b23ea2d18cd5312e6358cb0897531efe4cb48d08fed25fe46a4a478d5712ea68c4d6c90bea6274c4cd6e56099ac625d46738d532c1225caa64cd572992466caa3946b1aca3fb489694f09d0b25d46b18e84a357648c6418c972e46339c4b791cb1d82322ca0c935b19b635d46bb94772c2233bc8d5959128b55376c3494dd27b942de4b39a232f520bfc9d54f7390663dcaa65db2b35354b7e4b38b6d23ea656a8b9c55722e61f9cd8252bfac7261dab04d35b19b633bcd1853a3a746336a8a6cc97329225bc764931319a2585c7605add99ce4d6c98f95c49d87410c25891569c7b25ac25c80c112d60dec04a8e3d2d293dae4b580952b963daa71ecf853486449281cc96911a240e471e53c3b68e632cc4955419aae55049a8912d1af167466ab99d0b46357dcb089753265a57148d08d751aee3fb420d88ab25fe5644d185b0399ce525497795f71c366c0ad13c2570182689a95ccb0115da50bc9868cef19b6650495c953ca983405ca6055019aae53248cd91a11fda540497f5a9db19654f2cc8c727117666429eecaed27ba61a27b5d201344d4f76a268fa327ba3adc8c6583b9ab25324aa0912d288e60ea995d0bf2655692685f9a48a0f741ec7b55a49a65662ac6a895f529a94cae6ab94c9233650549955ac5b14e3ce4d61d13d35fe) (q (ReplayFast.packedGroup 6 0x602e4b5973912e66ac4b28980aae735cfc4b5554181825bba9a8cd5726a25504b9c55b98ac2405cadc539d92e64e747ab87231e6142e64b5896d2e2625ac85c896d12e658d4d58896921a2031c062913f2ab94a4e98e9292a17325b40b8980b12d53c06ba791d331c547168999772b1bf524cda159c186b208fcce05813a80647d48e98b6f2eb1582eb05981331be259c8e2963512e60e6c78098df238a58d44b98967217225bcc098e63203e582a780c97532864fac4b59aa712e144060be8e2aa03f1474374901f355a4da44b8856110524ee6889965d2a514716c6f89670a3a582cc0986810dd242e44b789691eee47142e893b912ce17447bb86810dd225bccb783a7309a25cc8799101274e54dcb548f011e1a58dc4739abea77325d47569943255225ac9dc9a151eb615543db93fd0b32025c41797a926c6051434e9b1122a94716b0590b912de604c4b48f7731be259c28e86810dd24714b05981312d265bcc6f8967217225bc7bb984d12e643cc9d39aad2ff547164ba8ead32864aa48e297990d02245cd5987b72aed5e664b9839b12d6681ccfe93b71eb615543db99872ee61664812882f104a4c84bd4902b28aa0b449b1883325b22324bf497991e2656aad0ad3a7276e213ca2053b7a74e4edc7a95a0792de681c7fc9a1528a959ee9d38f5329ce59ea880c96722024f248e293e724da38ac9d299d8aff7259c37489712b0e15844149929123266dca948ed12ff56136d959ab2b2df3ddc34085830f6e4ff404b996eb1bf582cc0990b931be613434090bb12de398c34086e9122e54bc2ea954b12ea6cccaea896aa17725cc1cd896b0962575485d8480b09b604c85c896f31be398cb0586810dd26134ac1984d31be582cc0986810dd242e44b79ac512e60e54879843f12d612bc9b689712b0e15844148f4d123259dc7b085190a4e383c34a869930063e7488985972a6e499c9da8ed11de2101c8a092bb2ff202247a3558392ea25acb0293413286234439e893525525a0c83480c102e24ff4cc39583012e40944b9839b087e594ca1192231ff9552ed569a2bb5c268aa911c38734856b1673186e92a5e6cac1d3938912d6526c2449533358a0e9c4b5949b091212bc9c489170d021ba47c68583237a54dc79c93b52fe23d742e792231f0a6afc7ca954b20265442d62d6fb018205c4d62551184264d8cd7f9a22b09b637cb059813309a604c85c896f31be398c374960b095a54449b496f53026582cc6f952f12d612b4a88848927120e9c374953332a25a14178832305ee0a747df8e05275e5becd6180c1314d5bd64b9843f355a25c42b088291e9a59dca8d8f9d2f6a499c7b0914106f65bd2c26c6e912ea4d044b584b12cfd637ec0986e92c1642e44b789691eee059c4b598df12ea3ab4ca1873d309a6ccc7719b4b22ce0e6c7ad90092502415c28992012d316136c09960b12d625a4c6f89751eee42e44b78ead02ce6134b0590b931be25d4c0989691eee24d44b7873d32863ab40b386e9107e4e2c1cd843f1e364024b2993c528aa3c148168833204a54d489d538bb1be25d485c896f3026582c4b48f770d02245cabb87b7107e650c756938b143e4c84a73882f0b9e56dcb3699e9226620cc93e538ba172604c4b48f772c16637c4ba8ead328625bc34089172aee1ba43f5938ab09b25cc1cd843f2012594ca2a879f2baa561ab4cd91d25b25a62c6fc96931be582ca97896b074e526c244991712d2059c0a5845504c254ccc269a5321d23ce4d6497eab1bf383c4b9513d8182629c79c913cb027604c4b598df12ce1bd4c059651293242e4c0998df12d641b44ba963512e625b4c0596512c1660e4b1a89730736259c28e86f512de23444b8856110523d3448c99b72a363fec7ce91391dda524cccf8f571dbe651c236990ab1bf637c4b553f392de23449cf974725b26a52836c96b302625b4b0590b912de41b4c6f896aa0db259cb1a86f512e6580c4b8856110523d3448c9a7d336e546c89c906d1dda5944a4c999f1ca66b9ab57c96f15da336c66e8cd325e66644ba78b6f1f4558be417962eb1fb25bc4688d772bd621dcca3528f92de41c4a2a88d52365561e4b8882933314e26242849f2a2168f67a697e12a9265d283bc9671d6a3ac4a8288bb20ed604ec098968ae7335fcaf9552f92e21584a9750bb92e24f069b499449e8b25c480b8f571cfe5d92b05d60b2eba25aab05d60b1e8a1ba485c896f12e63c3c9e08e632c6a42ec7b9909312d65ce4d1e87572642539cb889537105e0d4c2aa97d12e125dcc2cc95b7018205c4c53876522666744918837f25ce44f4b295a3da17225bcb058973278242ecd1e9b1512d66b1c9e090b912de42ec468960b0e7a651c9048aed26062eec96089731e8a68f45e7896b1a222c046c28f0f2396325c64192e7076a0ecc900938912de234439e994712d6424c7b98ead21d65154ba394e525b2156c9b195b71eb6023c8af9a9b2702561c2d487d30fd24a3a9c4cb8122d26b345e1931117ae4c5c9c48eb72c924634ae38cd32fe63d0486098ef32463b0498e98fcb62b234439e97a30bc24b9cd8a96aeb1d325bc468873d328e424c731939f1eae4e24ce2884127321f6c3e997112a6e4ff29c4c96f11a21cf4ca3939f27123d5c71487d9338968f6d60896aa17742ec4ba538782e24e1a9e0c96b358e) (ReplayFast.packedGroup 6 0x23d4508906b12ea25bc472839b087e059c80496532eee5152835c9670a3a16642b18555276e3d74b1b906b26c602ecc8e539f92d255fcb4188d11f0a3d6c2aa9987204a5e5441797a926420b44169939f28aa698c96c864132e6259abcac39b0b32600c28e8f5712ce45e421f979520b96ab6b05973930165d74ca1897521de239450886bf0b061b2cd5390f32a6e6ab437489712b0e5fec2b088290a32383c2cb96070d296a9ec05960b2eba5ce487786e912d666ecaea900d92e2561c2b0882930055d76b9c975d12d55f5628c97d50b2e3b4480650ef87361ba47bb93cd12d243bc47288f712d66a9c4b88ff526aa158441499293202444c38d85970b325ed49da8f530d7e581a877d75d12d539c6b9c839b1ce254bcd53896a9ce35d744b55739b0161ba4b05897312d65ce4738893f11ea23b449e90ef12de6cac971941f238a582cc0597391ce2284447a90ef12d6239449f88f711da24f44b9896f25c6484ca0f8e632c6a3c3cc8b9b2b0dd212bca4d95330912573c39e909311a23d4c7ad855528c65dccd0e8e8f012e44ccab288951f0a45c499d979f1f2a4844b28863b358654c4875835326c65992ae7d80b2c1639c44728a1112e625acb9c90ef12de4b8c78788f711ea484ca4d8489283e58d4c8b95cf30161ba4b058e7111ca28444b9896b2e7243bc4b792e32eea507cb1a9b2b2bbe0b44d9090ef192e25bc8e58c8315da4c0c4b997391e1e25ac5dd92c12c16602c73888e5127e284447b88f5127a4b8c909941f2c6a48fc8b48b81359a4c4498b8bcf17862f5c6b286e92eee526c2449533322e34446c28d51340e3acc7b387230e6253f49ce99ab210222d47fc997516de68f4580883122b611247938cd329ba3d04c608ec11d92430466d931d2d6257dcb0893292ea635f4af98d791ad2355cd2c92f31e022fe436186cf1c79681e8778c9712de472c6418aed260625ccb9c8f0f12d62eec960960b301639c4472893f142223dc47a893d25c6484ca0f9635247e45a45c09acd26224c5c5e78bc317ae3594374977729361224a9999171a2236146a8918d2fca3d5c28c852727fe4b94a2a9a07105220948ad91c327f2334c7a0843116de4304c918439227a4bf498e978317f25a8cc3495f71d825d3c66d92f32d626964b08975323364d449758b012609573ebd49a2306a60becd7f8251012a5e34ae795cb240147164ba96830e7a15548e28e28aeeb3abc75b9774b64305b49d792011eb66474d909a9aa47f12bc130814b08aa48fca9692b51c124702a0fd60b301625acb9c8e7111ca24fc50888f711ea24f4877897312de4b8c90986e912d23d0ca0f896904c21ba47a18f0f322e526cd29845521d265bca9994f309120b44c2699cf341a6b24900834aa83f25d47569a0735ea507c3748eaf0ab63df2a0fd41f2f5254744179af32059484e4b9896f36560e9c1da83b312ea4804909897512de6cac3748f431d5a64b4bc6521392d2424cd4d8fb7330e484ac96c96f2bbe4d8cbbb8f5b323a40ac2b18e2d25b264b42cc52e3b65628444728f0f0dd23e342c186cb328654dcc2689751eba4b8c2e78f39074e12bca4d93891f0a6afcb3e84890ac6491cc8e9510a1df602cb058e71127a23b447a893f12e65ce4787896b05925ebc8778f9312ea6a8c4b982c90dd23d0c22e99ad08520eccbc75aa392d258d4be4837d2f5202ec05f972906b244fcd7999173546688c94b84590896260412884b1012a3cb2738c96b358e5ce44b98e7112d6582c80e981512ea602cb928d5125ce0ed41d992011f6e431478789751f6e25bc5e78b012396325c3748c8315da4c0caef936331d236145dd808f1d6e156cd5b9b451dd6592499392c1231a571c9c08fd119a63444b2096812fe65c5c9888bd72dca63bcba793172e463b0491a8cdb1f694316a7290eb2236484cda2837b2189484e4b78e6312ea424cc748f570eae539c79199c52e2215543ea87e3242560564b59815358d507e16895df12d209844b79025308a515481589f123866ad496c941f24025fa40a293772aca5022c0ac96b30165ce44b9901d1ce25c944b483b507664804c0a905b1d5a25d44b7873d29ca415c8e186e91e864294d2a9912b02b602cb9c896b203a39c4981896917065124d5d89752bbe3614a928bcf30295c964b59739358e25cc7879a5f076a3e349b1991d2e4a0c047df4e7192d66b1c16483b507665e3ad1cdaf31c515ce64b5897330161ba4b058f7712d25ce44b79a3912ea424c738893f11ea23b449e994325526a6c2aa977322663fcc7144e71b4725ce44b584b1200a381c8a883b32d0a65441bd92011ce23f0c15393351d1a0bc417b994d26dd3a361a58e8d1cf263fad1cd80b2e7225bcb05896b12e6407447b901d2a5e0e9ca4d96311eee25a4b1a84b10dd25a14ca8837b1f420bc417b834f26426534aa18f5d02da68e4d4d85552ae15ce64b9980b1eee25a4b1a896b0962582c164908f2f5e675c4ba9739127e23d4476893d35e6567cb42573992d60b248028e0707665e3a877d9d721de5944d58583192e246ccc184f1192e61754b368f11286a27dc34b580bb0165ce44b3896b2c1642e447c88f711ca69f44b6599f92ce147437a89711fea561cc158561105266dc76985ab2faa6024ccf951b1e7a4a3ad3ec6f52baa25c42b08829336e69f4c1085af35cd))) (q (ReplayFast.packedGroup 6 0x398cd1c9afd12ee4de44b79b2b2e7e691c731907506f61ba4d90953734d63dc2d90dafd2e7e691c9bc896f1cc63e3c6b28977365641d4989937927b65cfc3749afd12ee25bcd959a471cc641d448b970112ce25ac78797752396325c6418aed26062dbcb879abb261651b49889317179e2c045dd96e52e465044a6e8b8125fa66545eb90cd1b0a0dec6888cd332464c748c582d305a26c8496b8d512bee5fc45fc96fd314a24fc49e8ec119b64dacb5895e92be256bcacd9611327a5db48d1932ab4733e3c4ba5313922e1ba441487ad0ac2587cca29312afe325ac25c809504ae5a54b6c8f851ea23d6cbf8518b9e1e25aca998d851a220d1475e97a9018211241ac835317f2445cc52918aa6f3691cb9f9afd12ee423c9bc8975107e24d4cdd9b1f34061fb449f893d3471514e70195d0a6f30decb80896708a60b2475e5a47ae022dbc4b589671a225cfcd7e897712d22e0c9ed816728ea25d46b1912d1e7625c466990cd348e25bcd95873d1b0a1ba434089171d5a6c7c3eb99c50fd62c0482b91c326f2514c78d839f21ae54dcca68e2d26c54de6576970f260651b497e92cb3246320cd5d930b2622592c86089771aa26cccd4b918d19b63f5c760518bae9e3b049798cdb34934bb4d245a4792d2691c1308167012a0dec16493ad23165ea4a2d9379341a0a5c25383209f1f424c7c74fdd979e2bb45b7970f17862f5c4b589672dee62947ee8fdf1d66669296bc2d125ae4d8c9008f5b323a38b4a6556e595da5c3c5e18bd71e825b948ae8fa2a43325dc3d692192c59514e77181671e36435c1cf936324026474a29992c9e7725dc49a883f122a1eb486156b596022f3c57692fd177661a44b596b51e753e46b949af2ae035c044b7973f0dde3e44aa89afd12ee3c8cb80896f332225c4a60837b2e7e3e442fe86ef2aa222ec28e9afd12ee5ffc06080bb017e41cc7ca896b012a6a244ba989b21ea25d441f86f90df625bc2fe882d104a42ccda1865d0c6242bc86e50f5a1ea16642aa94e6a8df1e74cfa57019f226bf44bb973f29b253042fe88bb0dde147484799bb2bce41cc37d896b2e0225d441f89170bae54d4d79946f27f153061bd973f0dde3e44aa888bb0a3a6bf44bb94c1354225bc79197ff01826b02a60c97110525302791c37b11763e349cb99d133be6112d50d08f35fa25dcb9f8f910dde22ec28e99bb2bce6a84cf98975107e24d479193f8a9835cfcd7e897712e2530488989150e4e1eb43ba91df27ae1f942c2936121856b064b78e6312ee6cac83a85fd0dde41cc48b85d7368618c4bf885550d2967ce1be82c908a63af2bffc51d0696674477954c192e21eb448a94c09f235cfc4b48f911eed436697792eb1b0a60ea75ec345344602ec05f962a9f233e444b7896935fa25dcd95973f0dde4f6c4ba873d1d7a059c34085d71d5a6c7c3db87eb2cf64e9c82b90d92ffe470ccf94ebdb5fa25dcb9f9b1512dd3e464b4973f11766bf44b593db1f22454c4ba5a49ad624c74b088f7f34913e464b4826102ce0b2422e918b032e10b28a9c97722a61ed4d8f5a4f85921154a2d817b349d622e669897115da42fcd2c8cfb19fa51ccc4592f31f225564a9e5153b3fa3a8c7c75b15a32e1554c2653c194524872c9dcc8315da4bb48d18cd332765a2a8efc971122a477a8d3cf231ead3996b0896ed1cc94cc6b088e659efe5356c5594d49f7b0ddc1a24e95a2d23a52ab7ce232add6a765808e0d3539446657691189d2b2eec5e15217ab723d5ac0ec8292b714a7e5768cfb19fa51ccc338821311e4a7ab4fcaed2d3e500a88cd8132232500ac78d6a328f95cfeb9f98f112da25acd13981d04ae50a4060837b030e485cbef834b35ce3a547de8e6526615cfeb9f896ab1e325b41649a7aa93b5254645964d1ac625d46738d531a224d6c9b89a31293a33bc66d8cd106520c72d4ccd651aa66a648ec98f0a663014499891a6abab1bd42eb8694aebf25c4a8c97beb24f5d9cbe7575592e25d54bdf4dff99a659d45b74f25b11a3c946ff5079adda5844a805921b24241e2b05cd5112e625d46b1912d3221602e1bb82c906895ce61bd8344b5fb6bf4b9c980b2c16649c9e6975f11ca25acaea994512e15d7ebaf93c112e1649e1cd9afca4331ba49f591cca7834f0490c5afd92e66bf4b9c980b2c16649c4b59b152496454c75e9ac111ea3c428a9c97536666b1ac93d73912d2649c4b997390baa582c97383a712ea2274b369153096225aac93d92736666b1c4b5592792e6602c3748f432e72582c4ba8ebd324e3924c2988f529796c564b983a712ea6c544b783b507660b24a2d5afdb0165ce44b9960b35fa4a244b7980b1eee25a4b9c89730baa582c97383a712ea22742f0966d35f64372d7edafd279a39c447a8f10a5135ce4c058f7712d2494475c8eb51d624a2416483b507666262944ce71251256b2738d00512d55ce6c0586e92c165ce41cd8e7121de5d744728a1111ee23d44769aa712de43ccd56900d26da25ac2578975273e6a9c4b7960b30165ce4877839b0dd25d74d56900d26da25ac257897521e623b447a8a1111ca3ab4835882f274a25bc39e839b1e366994d2280bb31054e964b397a926420b449d2977720564b649008f5d2fd23e7c7a9506bae72582c1cd980b0dd243bcbae9aad201a4db44b584af1d5a6a9c4b7897521e6) (q (ReplayFast.packedGroup 6 0x43349b55b55a75a25bc8e58c9719062bb4981896917065124d5d930b359a4c4498b8b6d25fa691c4b38b0135566d54b919411179e2f5c4b5973f1eee6bf44bb86810dd2354c4b98d11317a25d46b18ead1b0a56642c18585204e392ca70897119a6648c98e95f7322624fc49e86d117f26ae47608cdb2d62540cb088d751aee695cba98419115622a45899a0b2fba5764976591392ea25dc8138f8d12de1cf44b3851d1fe252c41bd99130fd65104ce893971fb268caaccdafd12ee5cfc9d6896f12ce62f44ba8d8512d2691c7568d632396325c6418aed26062e0ca249abb26166b34988931716da4bf45809aab36aa5c8ca088bcf17ae25ac28e86e91aa625cc68893eb12e2334cc919599127e24f4978950319b63b04d5c8bf901820decb1796cd298a579c08496b2ab332e0c5768b6d25fa25a49819449359a691c4b38b0135566d549d693eb19a6648c4b89afd2e7e25bcc5e8d851ac6472c64b8c8335764c2c98893172e4650445e78bd712d614743748d531a220decacc950319b63b04d5c8bf9018258bcb6694c52bce0424b5952f18a3a1ba46ba8d7734ae39cc45588a9356e4094d2d8f56ad675accb5a559997062bb45b692fd12d24c0ca249acd348e259c5809aab36aa4eb4669992335fa5cfc4b789751b0a358c8e58c9719066aec9859311262e5c8ca088bcf1eee25cc6888d751aee3f5c20c88ab11523b04acc918d2fba336c88e92f317764bc27ebcb6d12ce2bb46ba8d77083222ac454918d2fba3f5ac5ed3db12d16816d2290d6a75b0b24b9f9a470dd225ccd7e897712d60df49d689190ac264a4d02998d087e62f470197012c864b6cbe08fe1068962f61be82c912ee1a04c5e53adb48e25cc4b893ad2f92380c05d80bf2ba13f8604a8561123220a41be86e91f1a02ec05f92011fc247fcc0191f3230a0a5c7ca90a12e8a6774b8f57c19c0620a436586090c1a5f04a94983d1eb64804c9b9b18a5b70b24b1e945aac8725d44bb89732cee10fcc94856110521a0437487ad29c224d4973884f109a409c7ff96432a6e3d6caf092db30064ebcc82914306065ea2c82d00d360a3e742f087df25464992cc6c96727d63e34be4599b92ee42c48325a0592ee25a47bb9a05333601243d6998d239a58b270ace1532094eb69d682c906fa25c4aa38bf919a66bf44bb973f348e1a046a989731a22320c981896716da5a5c28e91f50bfa51b4b7198972c9643046c28e4712ea358cccb8b8125fa5a8cce5931d1e56334c576930305920df44b8954717f24eb4b4b96e3190651b4c4b964b2182259c8fa8b6d35fa5cfcd2389730a3a391c4ba999717024bf4b5199cb191625dc8588d631b0a2c042fe9251179e25ac34086e91aa6344449a8edb127e24f4be499bb017602fccb991f31f2a1be4d918e732a06336cc8d8f2531c632845898b1131966d1c8c692e1193216cc7b387351caa43ecb238f8520664a72795cce7219a50bc795893f127a66ec84795c534ae5312795c2c906fa551c795599792ee259c2fe82c90d021ba422e97c9017602fccb991f30c72665c8a54edb92ee565ccc48eda9c8f6bf44bb973f348e0b244b893ad12ce1a04374897329665f24a2d90a332e6391c7ca91aea75b691c4b593ad12e20b244b9963d28b55c06229839334455e3e22982c934460ea41d5978eb11b2dbc5c092fd12d2259c5809994aa8f03041a25adb921e22e4d6d5a47b48e5cfcd7e89770dd21a0448b8f7712d2551c4b78e63311a25ac04a837b35fa25dcb9f9a471eee25a4aa3896f1b0a325c64193032e022dbcb879abb261651b498891cb262e398c5c092fd122e1a0467389671a222eec5e1961f12d602541bd973f348e3ddc4b4954712de398cd7e897725920caca6a97fd1fa55356d238ce7219a551c4b791cb192e320c981970116de5c3cd5d930b28da4c4498b973f1eee2e0497e837b2dfe25ac25c94cf2ab24b2cb91941126362f3c5dd9869012a4b24195955517862f5cd7e8d1119a6648ca1796111efe53546b29a7f338a5a54acc8bf931de5d3c76092f32dda4362a6ad0cd348e339caa3970116de5c3c981946d2e7e3ddc5c092fd06f65bfc4b584b9299e55649658cd3324650bc4b791cb192e320cd5d930b26224c5cb91941126363444b088f7f0dd26bf44bb8681122e5554a6a8d751aee566c1f188b11d5e156c92395230d3153566c294d52d6a6b62b0fc9751ac644b48499b532e46587c4ba8bcf17762f0c5eb89690dd225ac9b891bd0182690cbba99d127e64d14a2695c0ac3f50446458ec1292a587ac46c9712ebe15842e78694b6a72f3c5eb8f4123a66d4ab0fd35b2c223dfca6a96ed10521584a8c961f293e0cac82198b4a6e325a45fc8bcf314a2f5c5809994a90f521ca348fd6aa8f691cb9f8f7712d26bf44bb891712d6551c4b580952e022dbcd23973f1eee2e0497e896919064c0cb879abb261651b49888bcf12ce5364b7c8bf912ea358cc4b964b17762f0c5eb98a519165934be29a4719ce433498d8c8319165934b9f8f7712d2424cd7e8977107e44b41bb82c9122e1a04374970112ce3444c059a5f2f5202ec05f977528a636146a89b3326e25714b45988d285e3284ce58c9919a6398c9bc554792e25efc2b099290f66551cbeb909312e94de6a8c8fdb2086678a8cfd19f217e14648955a47ae7e6bf4d23937912de) (ReplayFast.packedGroup 6 0x6aec985998917765494988931736aa2e048488b6f25fa691c5e19b532e465044d7e89772e7e25d40b8825712e6030411b823f087e629ca9999f92cee063c5ca8d851d996c164bb868112e220a448c8561361e1eb4ca29b0526321f64a115a9997f23f945809317332a48b4c4b9723282264845dd9118b243320c64b972312e625d48448d6512de472c6a98d1119163284c908ec112ee1a04b7e8f8d12e610fc4ba83931a226a6466d8cd32cee0decbdb834ab24325c466891d91b0a6482bdbc2ff2f6d6a666418c972e46322c760977912e625d48448d8535314ff60608f5b330e15549fe93630d3a025ca7290013622508a848d3ad12de472c64b8c83260656648b49abb26162e04d669311262e6bf44bb973f348e6d54731897533121ba434085fd21224ee45fc98972e4650446c293570df63e5458091f50a3a25cc8448d651aa666d46458ec1317a0dec04a88290ac25cbccc19b1333a241c488a99b6b36b2f3c74a8bd717022eecb4f53b98a3a54cc4b9843f0dd205c4c538257046e08fc0cd99f912e220a448c8561277167e679c99f8b31325accc493ad12de472c64b8c83260656648b49abb26166d544b391f517022db497e9871245a4c4498b9afd348e25cc4ba90891aca354c6889a61897202541bd896723ea25bc8e58c9719064b2cb91941134c20304d739a27241a615471f914f1ea969864b391f517f25a8c6c29910b51712e406098552e0966264b59b5535fa25dc9d6896f12ce5cfcd238d532b322e048b48d6512e625d484499891b0a49442fe97fb2396325c641930335764c2c8fa8b6d25fa61c49169311262e4b2cb91941135166984d4593ad12de472c64b8c83260656648b49abb26166d544b391f517022db497e9871245a4c4498b92cb2e465044d7e89772e7e66246c292510bfa5fec374868121223b3448c8561361e5cbccc1921b336e24cccda88b7222a6b9ad30cbf926ae5a8c7ca8c8b1d8262f404a9a5f1f7e572c182994c9d9b691c4b98975211235949d68d531a226bf47665a8ba75a25bc8e58c9719064c0cacc916935764c2cdaa896723ea2e045b692fd30e248b4988931725965c8ca089afd12ee5cfc6889a471aa635944b98975211266246c292510bfa5fec9f58ecd99a6648ca818cdb2d6a3b02cc4c96735fa25dcb9f85fd0a3a1ba42c18555331258bc2cc5599ae7e4eb44b79b551cc66bf44bb9a470d0225cc7bb9599126a3dccb4d8ecd02ce25cc21f9a8a9d9b58144b594b1109a409c76697d0ab334f6c4ba569b92ee1a0437489670a3a17f485894b120d2213481399572a6e1554489890d2d3616644129646ab2f25cc7078d631b0a354c6419596b6ab4eb44b791cb192e4c0c4b48b8328926aec9858c8336aa5cfcacc9a6117f23f9498b9a471eee6bf42c189770b0a25cc7078975204e1a0449a96c119a643044b8873d1d5a358c6c28b011f1a51d46a9896b179e6b34ba098972d7a5c8c5dd8bc317ae5a7cacbcc8b1d8262f4d1a9878ab336bf4b9f9a4712d23ddc4bb959912ea24d490c8cd3275a25bc8e58c9719064c0c5c1944935764c2cd669311262e43045e7896b12e21cf47568d6336aa51d43748d5312e63444acb893f127a3614a9c9afd12ee5cfcacb8d85127a24fcd2389691eee56644ba89352432334c9d6896f2396325c641930317065124d5d930b359a4c4498b90c112d609844b8873d1d5a358cdaa94750d021ba46a989731a220304b30986b2bfe64742b1977334ae598c5b792fd2596648ca818cdb2d6a3b02c35c16730d6649aa9ccbf9312e648cba080bb323a2eec2b18bc32ee62f5ca9c896f2e7e1ba4d7e851d25e2540c66d8ec10b3220bc41292d92dee4c8494a915aaa73695c5b7950325fa4dcaba0cee302ce5d0405f953924015d06c35976782ce10fcbb39740acc75dcc4b4826102ce25cc21f896f0a3a064c0cd8599105e620c96c9663348a40ac9c18f1b30da4644769879935a23df49b4966eb0d70e7ca42986aab2f6bf4b9f9a4712d23ddc4bb959912ea24d490c8cd3275a25bc8e58c9719062bb49818b8328926aec9859acd26224c5c8608bcf12e23ab46b19b5528ea354c4b98d112b2e2dbc97e92cb32463fa44b59afd2e7e691c4b48f7712ee56644ba93ad12de1cf47569b5502ce25cc21f86e9018243dc90f92e7204e3c6cb2999270a265a649e2521fb5fa5cfcd2393ad12d23ddcacc8ead12e66d544ba896b02ce03044b7873d0dd2487c9db948521ae67541cf93630a2664742b1962f0b3167564b49b5502ce6bf4b9f9a47275a3ddcacc8ead12e625dc340897512d643dc49a921912e203044b7873d1a222e0c6b1959716de487c9db948521ae09848c88d8519a6472c64b8c8326065124d5d930b359a4c4498b90c128ea4bf49659923263a52c47ae93632bfe61e4cea96b51d813fa65fc8fe91d82336c6c2976f1aea35dc88e88ab11524bcc8c69850a76f25bc39e8167087e3c6cb2987eb278943de4bb89351d99565e4b5896902ce10fc7bb89770d02565c4b489771dc625ac1308f77126a059c06098a72cc267040c9819f1d9a43dc427884d276d43de4b4896b04c225dc7bb868121ee59ec79c8f5d2c6e5b3c7c2808f24d640448aa8e8334d1565eacb910d29624b9c8138fff2ece6892766c9771eb63b349739926ab3325a4daa9a471c1e25cac5ed77912e2)))) (q (q (ReplayFast.packedGroup 6 0x35d46bb9a572fa622a437c8f4f0cb240bc35196f2a7b7540c66d8ec12d463f7c5898b11231a16c487d94cd0c864f3ad05cb8125fa4b2cc91931d2bee682cd7e89772e7e25bc4b588d101821b441bd958d2c5e690cce89a3eb4172fe4b518ec126d6336c6bb96b125c25844c71975325e64bb4d05525992de43ac41888d106f624fc34086e901821b44aa38fb72bbe5d1ca2a92e5356e169492c54cd8b0654dc81394e729996986d23897321124eb4daa8e5316025cfc374896f35fa25dccc4893f127a49444b385fd2c8e1474858935919a62bb4981969735764c2c8fa8b6d1b0a472c64b8d11190625ac5e7946d34c24eb44b79b551ca65cfc4b399890bfa234436193db1c7969869888bf9262e625c860992327b62e0497e96a31d82336cb589611246e4bb497998e331966d1c997974f17764b7a9acd95922266a6abb2d76510364b2294fcb8115da4bf4673930322d26aec9858cd112e225bc8e58c9735fa320c5fc8fe516024c5c8609995245a625cc919911263e5714a178cfb19fa51cc94f8821311e632c9ac56e992e659141bd8393012a5534964834506960bcc17882ef2dd26532b70c37b12e60e4ca99809525920bc417796c50812503c12896e0ac8f259c28e8cfb19fa4824403880f0cb6149c3cf92830b56591a729da4712e625d48448d6535fa5cfc6c29b55275a25bc8e58c971aa634446418aed12d6394c4b88cd134c2691c72989710ac26bf44bb8919105233444b9897521123594b9f99891b0a4eb44b79b551cc6472c64b86810dd2354c6888c8323b21eb47fd982b2fca667c7078b8122d26b34a569311262e43048b986d11e7145ce5fc989732466a5c66d8ec12d4645cc97e95292cba2dbad30cce71eee69845c09169336a6b34a568bf92622625c58093173246430498f99112b8a50bc67d8cfd28e65fd4aac96a327864bda79cd8032f59667e4b89afd12ee1eb448c973f12ce49442fe999e9ca725d44b59533179e691c4b9839321123594d7e89772e7e3614daa93ad12de472c64b86810dd2354c6888c831ca610fc7078b8122d26b34a569311262e3ce49d6896f12ea5cfccc49a4712e6394c7079b550d866a043678e3c9e732fe4c4b972328222c048e98c8b1d825de4c5e837b2c8a540cb3b99011776337482e92f308065534ce8834b1e72413c1ac8feab4c34eb44b791cb192e320cd23973f1eee2e04a569169359a4c4498b896b12ea25cc8448d6536aa354c6889afd16da4bf4d30554d817655349004e53979e691c4b9897521123594d7e973f1b0a6d549d6896f2396325c3748d531a22320c576930312ce2db492896970a3a47d4d5d946d26164c4498b8e5312ce14744b589752e7e662437480c10da2095c1bd80952c5e572c1a298470b31394e5fc989716025c8ca08837b27b62e0497e96a319163b048a698bd2a0620a42b08cdd2f6266dc97995df31c6394c5885989b3126d54b9f9afd12ee691c9d6999b2f3656341bd896f1cc61a044b5906535fa25dcb9f9a470d024eb4daa998933365e6c1bd958d12d65a74b7e8fbf12de398c2c1902722d6334c5808bf934e256648b48b811a2236148668ce712de472c64b8c8315da4c0cd5d930b359a4c4498b98972e46504498d8d631aa625ccc91942f2b4268c46ba8d7719de22a4455841919b661748c68ec71d8141964b89065109e455c76199c7284e5bf4d4c8f8d1f2a3d1cabe997d2d8d509e4b5837b04ae689cc2a9426a2d73b0c7ed569db5fa5cfcd2393ad36aa6624ccd979b12de56644b59a7112ee56341bd88d1018246f4b179a4333a268fe1bd80c104ae6d144b780f7344e68fcb4e97471eca576c81b916b31d96d16da280f6af375e6c4bb8935361e25c44b7873d12e610fc4688e630d020e4ccf8896b2a6625cc1c98977126a6c3c4b8843f12de234473186810dd205c406098a7237a6704c48965333f2559480794b120d24ff481359f1adfa160c81394b10bc667c4c63579b92ee24d4d87897112de1cf44b9843f11a2398c3409605296241a4973884d204e54dcbe88f5b330e05c406097cf1f6e04acbcd94ab20b967c6cf88894b3376d549d6896f331256648b48b812e7e398cd7e9a471aa625cc688896723ea666c7b98cd312de472c64b8c8315da4c0cd5d930b1602259c5b692fd355648b498893172182339c4b890cd263657dcd7e8d852596648ca179611291e25ac8668ce721126a2cc438bf92d45523e6b195a12ea63f5ca474f739cc63dccb4d5989ae7e4eb4daa9afd348e25d4cc4909112d669c64bb897334e212e44b9839334965bac04a837b25920c8c19396452a660e4c3408f6b012a0dec9648323064e54cc1c981710182629cce09ac29ed75bf47b58fbf1f2a09441ac9387358569c64b8856112ee246425c809506f625bc7318681336a5bf47c6858334e25f5c30495e51f2a55f47a38f6b1c7d6a664b8856112321a04b7e95e50b061824beb4e3f81ee050c71f914f1ea966d64b88977123202541bd843f072625bc34086e902e20304d40920d2ca6690cd0499450d5a40947fe8fa12aa9474e5e78e9517ae5bdc8e999b4a12325accc493032b3245a4d5d930b17026d549d6896f2396325cd7e973f348e320c8488b6f25fa6a644ba9a4712e6662421f83932e7e4eb44b79b5535fa05c4d409653360a4eb44b791cb192e320c981959922d2) (q (ReplayFast.packedGroup 6 0x4ee44b799d12396325c6418aed26063ddc8b49abb26162e04d669311262e2f3c866958d19ce2344b78896f2396325c641930322d26aec9859311262e6bf44bb973f1b0a24f449f86e90a3a42c49ac8cd321824c6cd0785fd12de234436186d104ae690cb509b452e8d683e5fc9897324650bcae29a572836196cd0756f196de4bf4b78896f06f66744c41958d11a21b44d219a3eade32fe4c4b972328225bc44b98c831d5e51a4ca396a31f423b04a4e56f1960266545eb98a519163b04c88914d26b635dc8c396f125c2383467798e31e7d458636186cf34864582d07c527341d4ee64b791cb192e320c981973f1eee45a4d5d930b17026b349889317179e43346739afd1f1a030487d8bf9312e5c8ca08931b32225714a17992319a64fac5b792fd314a2f5c5dd8bc29d2b6d549d6896f1ca66624b9f9afd12ee1a043748e952e822f3cb9f93ad12de6d547319afd12ee3a54b02906912d6358c7298b01126a691c4b99647087e66246c2893d127e472c64b86811aa63444641930327722dbcb879abb28da4c2c98893171f6e4eb44b791cb192e320c98193b916de5c3cd5d930b28da4c4498b8bcf2e7e6d547319afd12ee3a54b02906912d6358c7298b012c8e66246c2893d127e691c34086e91aa625cc7c680c1017602fc5fc91f3312e5d9cb918b8128224bf4cca8bd7314a322c76090fb317a20a42b0995930065a0cc0e98729f6f3edc90495f917024bf4cca9b5317ae5c8ca0897b72e7e691c4b99afd12ee1a049d69b55331224fc49e8e532c8e3a544b7960512d657e45c08fb716de358c5808d851aa6320c57686d121f62eeca6e9b2d19163b04c5e962f35ce6074d2a57b797f262946458ec12ef25edc6a9931d2bee5cfc4b78e6335fa25dcb028b0111a225cc5768d77225e461c97085832a6e3834c71902732b24bcc6698cdd25da6032bdbd36b06f62464b3b834b33a65edaba0c73d11a21784abf909b11c650d2afcc96f0e7a10fc46886e902ce3ab4afc90eb06f65d0429094e5011e49bcc5995df0ac606c4a2a915f367143ee3749a57225e1464293879f2506199c73953b9ae7e4eb44b79b551cc66bf44bb8e952c0a41a44b58d631ca62c04b2388d13312361449e893f2396325cd2386810dd2354c4b98d1115da4c0c28e91f526b2334c9dc8bf92bf22e048b49acd2dc6625c98b9923218243ecd7e89772e7e691c37493ad12de6d547298e952c0a14749ac8cd32396325c576930327722fe44b999892c8e25acafc91692dc64c5c8608b81359a625cc9191f51ac62c0421f8d85127a24fc3408d531a223e3405d80bf32e647cc7ca86f91ce6540c66d8ec12d464bdc8e881312e96417287dcfb72836540c66d8ec12d460dec97b99d116262c448c685b30b5216c487d94cd2e8e19049e7541b8a3a1ba46ba8d7731e6695caf588a70ab6165ca0d86a31e9d57e64b7873d11a21ba4756837b2e823d6c05d808f29ce3edcafc98831fb25d1a9dcd73f275a25bcdaa8e5312d62344cc480c10da2095c7db837b2b1a690cda299d12e8d3a569d6896f2396325c64193032c8e6bf44bb973f348e25cc707916935764c2cdaa8e5316023a549169311262e42246c286811aa634444b58bcf17764ee45b794dd2dca5c8ca08989117f2521c8e9934519163b04ba7977925e64c7466e95f72d625844add91a11fda4bfc8d48d7d271a355cd2c924d19a5521ed2389732e7e6bf44bb8e532c8e62445fc93ad12de472c64b8c8315da4c0c707916935764c2cdaa8b011d2a48b4988931712d62f3c5dd93b916de5b94b91941129ba2e041c9843f224e42244688d851cc61a046888e9323a2521c6458ec12ef23c049798cdd2d62584491b92ed19a60decb22995929c21eb4aa6884f204e21ec7db99d12a6e661cc21589192d60e4c21f81713122095c21897cf011e4b329dcc96b275a25bcb23973f348e25cc7079b551ca623442fe93b923da460c7ca911b2c8a5534bef53b9b5fa25dcb9f9a47275a25bcdaa8e633312591c4b593b917f2472c64b8c8315da4c0c4b98e0f22d26aec9858e5316023a549169311262e1ba428e90b126b2334c86091f517762f3c5c08393087e449c844873d1b0a24f449f8d111d26474497b97f32596648cb518ec119b65ac4b08923725da4bcc1bd96452e9e55345f299d13106457c83890811062456a9dcc0c12771591e7299b55275a25bcb9f86e935fa25dc4b3851d21624d644b89afd12ee5cfcd2386e9275a25bcdaa8e5312ce1474858935919a647d4b4b8d852c8e3f5cb238e5336aa5cfcd7e8977348e259c4b5837b0bfa1a0437484b92aaa0fccabe99732dc20d2a7ebcd6319ce43344b791cb192e320c9819abb26162db4b9f8f7717024bf4c38922d26224c5c860931b1aa625cc6889afd2596648ca1795c52de233bc66d8ec116023f5ab23dafd12ee5cfcd2386e9275a25bcdaa8e5312ce1474858935919a62bb4981969735764c2c2fe91f524a22db4cc48d85127a24fc8e58c971aa625cc6888c832c8e2c045e7946d34c24c446b193172182682cd7e89772e7e691c37493ad12de6d5472989670a3a42c49ac8cd32396325c6418aed26065a5cd5d930b12e66624a369311262e4304d308d631602398c83491f524a22db44688d85127a24fc3408d531a223ab4875883124b22fe4c4b992327b6259c28e92510dd2) (ReplayFast.packedGroup 6 0x25cccdd980331cf249cc73580bad7e5dc4d58980b315e0b244b4970112ea3cecb21580bad7e5dc44bb9ab1348e55844b999bb26255dc6d23977112d6602c74b81752825602e6419a472ee25afcd5882c92f5e4facd778c8b30162fe49818f7722d26aec4b59525312e59349858fe52c965f140fb856110521ba4c0189692ac2481cb558d6312ea5bbc7198377069e36146888ce712e63544493912d328a5dd47be912b2d1661247a688ed11ea5cecb125849b092506499f8c9919a2671417f87bd2a9260d40ba90a4aee30b24bb89ab112ee25acbc78e032a425afc37488292b3a4b6c9aa552185923ddc4b496bf0f661ec4a9093b525b63f82bc7c96b2d7e25dcd588f7712d264a4d23956112e65e3c4ba90932ebe5464b12949f0656410cad2580bb562691c114980a9d7f16b4c185ab192da0b24d3d554185de498aa64d4c921a9503638e940cad7f5afc4b89541348e25ac0fb92daaa8355044b982c92d7e58d44b4845d3562259c75f99670766516aaa0d6bf12e2691caa08e9702ea25acb1e937caa8355044b689712d7e66ec3749a472ac25ccc90382c91f26675c688984f1b0a2fe46698c8315da4c0c4b98d5112d607e45dd92c11fca61fc0b38175170245a489f9acd3446492c5808bcf312e1164225977506fa5ea4b25972906b2430488b95dd1916672cbd9897312ea691c7d39b33107e23b49ff91a6b0ff55045fc8c8315da4c0cd2396bf12e225b4ceb897312d62eec9608fe503ee35444ba82c91f2666ec6888d850dd2334cab0987f179e6c341be97a928b62e048b4972906b20eccd669a232bc6492cc4b84592eea592c88b90c12bba322cce58b012f6625ccd238fa727fe6882bd9d2932f664694242974f31825fcab99d6bf361a25a2a74cb6f16022bb45c094dd353a53a2c27d6bf348e5bbc05f941312d54f7667390cd285d5afeb5f93dd12da1ba45fc984f1a225ccc6a98973059225dc6698971348e55846418aed260666ecb7d893f127a36145e797c912e25ccc4b98e0325b55f264b38b6d2d2e494428e93cf23ea17f4a3696e30df22c04c4b97c92c9638cc05f90c123e66c8ca5989751ac639ccccb8b8125fa5a8c64599cb2a06336c8d28f2531c632849708c991cc640b477d9026a96752cc8518e4d28b55afe4b4973312e625c4d2396bf1c9a4b6a9eec2c927b945de870979304a245dc07b584fae6625cc4b5984f12da3ddc4b486e906ee0b244bb8971348e66ecaad8ef71c6602fcb7c92db23e6514c72693f12cce59c44b3925120e6602428e95e71eae452c85390a90c62426ab99d7330dd225dcd6d98df12d258d45dd82c912e266eccf9897529b225dccf98975107e691cab089172e6666ecd6d98df12d20b24d8f8935243624fc1be972935e61fb471454d999ce0ddca6c955b2df624fcd7991531c064b6a8a9c971219a334c641930325824c9c8b49525262253645fc98972c96430498d897712d236144ba883f225a358c5e196351702344448b8d512cda57142eb942f16de672c97e8b01223167cec6f896933e658d2b99c2c927ba25b2c6fd8df1eee1ba47a1897735b6117448b82c9348e5584b99842925ce486c49f915308ba637c3748f43059210a41d49a4ea2a725d48a99b1f126a1ed43db945f2d063e444b558df85924f744b6540d8bae1bd4a0693d531bd3e46bd7837d1f223e6acfdc45526c6569ccfd8f1ca46746a49194e6b832a071acadd47532b54a4e4b88cd32525517e1be82c928be39ac727945a9cd7517c7359af8b4df25dc41487ad122a1c9cd3793c10b066ca29e0c97727824892b9fccd3219a6922d23da472e7e6bf49d69b551ca63a5489c8f7722d22e04673897712de25c4cac856110523344b2388d13312361449e893f2396325c3748d1119062f3cc489acd295a4c4498b90c1246e1afc36586d12a6e2c04bea8fa917f242c498d989716de648c97e942f332a5784d1852379a22691c4b98d53275a6d54b9f998935fa25dc49f893d1b0a394cb238e953122358c91b896b22723ddcac6837b12e2158448c882912de398c34086e921f64facc0191ff16de4a7c36186cf34865eac3d99038a46f5cfcd7e91391eee25c44b78f8d018243ec9f58b6f253d62465e79afd2e7e691c9d69b551ca63a5489c8ce712ee25bc4b899590ac220a4668964711a266246c2893d127e472c64b86e912e6344498190891c1e62445c0916917f26b34b71989716024c5cc9190c136061afc36595372faa3ea4858942f16de584497e9237332a57866778bd719b662947605b0392de472c64b8aed260645a4b71931721822e04d6698973246320cb918bcf19ce15844148d5312e64facc018b6f25fa66545eb98a519163b049ad8cdb2c2233bcd81923725e633ec67e947330ce2084c4798cb31c544e64bb896f12e265642b089191052398c34086e90e7a53843d6884f204e44e4a8d953726b25784b8487670fb6420274ad303348e5cfc74a8f7722d26aec9858b81219a394cdaa9afd12ee56341bd8ce72c8e4eb44b788d13312361449e893f2396325c3748d5312e63444641896b359a5ba49888d63262e4ee4b788eb11d6a5134af5916117f2625cb91941126366444ae296a3285e4bf4c918b6f19a614748589358ade33a541bd8d11348e25cc6a993ad36aa5cfccc49afd12ee24fc49e8d851ca6591c4b596e91ac6))) (q (ReplayFast.packedGroup 6 0xf94ca395b524ca45d47ab560b9d8e602c4b78f011eee25a44bb95f52396325c981916935764c2c6418bf91fca4c5c6888b810dd2691cab0896b2c1610fcbe58d6322fa577cd2f8d85240e24fc49e90fb06f64c84ce89729179e6b3471980bf312e47ccb91842b28224ebc9bd8fa1217a3c047bb8969301625bc50f88d10dd2691cab08917107e424cd7994e7254215548219773300662d4c3a9768a17b354c85e9ab0a2fb25dcafa8ec712d6582cbe58d631e023ddcc05896f2396325c981916935764c2c6418bf91fca4c5c6888b81348e0dec8be8d5332f63e347df835906a656345e79acd1776625c5e1972317ae50446c2917735636ac4c88820117c65bda8bbd1771d360994b2f90e0b2f745f46a989772bea3b1c4b5960b2f96358cc05896f1e023ddc4b490cd2396325c981916935764c2c6418bf91fca4c5c6888b8119ce1ba4d239561240e24fc49e8d8521f62f3cd6698972e46504498d99112b8a4f74c918cd327d62dbcc46997aa2fb25dc7808f7712d257d4763980b12de25acb0597cb1ac643348e58c97260645a4d5d930b19062fe47f293171a222e04673912d21263614d6698972e46504498d917d1f7e54dc58093ed32b2334c5dd99231fba4e5a8becce7219a602c4b791cb192e2bb49818f011eee45a4d5d930b190657d45fc8fe5262e2e04d23896912ee3b1c4689acd312e5c8ca08931b1b0a424c41f912d1ac6344473186e92ac2481c49f8b0122fa410ccf198b72a32463466992f732464dc49cb517d907e245c7809adb1eee25a4c05896f11a21ba4d239561321662d4ca3832b338a3d5cd5b8eeb0b4e16948be910710c6219ca375397a7ba3b0473257cb872612e4be595df299e688abe5d645072610fcbe58f01301625bc1bd84b9072610fc3749a472ac2245c7d28f8d1f7e4e5cd4a9555316a0f9419582f105de67147cc83d8af970decd2395412aaa0d2c1f78e33275e10c2a67c3ef2d093e667cc8f56ac1725dc7808f772bea4334c05896f1d8e472c64b930322d26aec9858c8317f23f9498b8d111702339c4b98d51225a3614899960b12d612e47808f7712d2602c4b7897712e636147639093122e3544afa90cd2396325c981916935764c2c6418bf91fca4c5c6888b8119ce6b34c4b972328224c6cafb8fa51f7e54dc1ac93ed32b254cca6798b52a1e2dbc5dd92fd2d6a5f2c7609078ac17358cd6698972e46504498d960b2b8a4dc49ee92fd1bfe648a918d67519a544ce7808f7712d225cc849883f35b61ba4c05896f348e5584aef875729ce697cbe88555127e5c24bb9913324621d943b185989f4b12e47808f7712d2602c4b788d10dd2691cab0990b316a5ddcbba994706563e947ab4ec792ea25dc78095f5301625bcd238ec72bbe566c4b5977112e610fca7b8e4d06f64a9490099d0ab37577c4ba9a4734be25acacd843f2c8a53dc9d78e332e71566e4b98d5106f6566a763cd6512ea602c4b791cb192e2bb49818f011eee45a4d5d930b190657d45fc8fe5262e25dc6888b8119ce691c763980b12de3c047bb95f512d6472c64b930322d26aec9858c8317f23f9498b8b81348e3a5c1bd8f011eee57d44b5916917f22e045e79acd312e5bfcafa8f011eee25a4c05896f12ee245c4ba896b09721ba4d2395611f1a38ccacd8d512c8a4ebc8ed97752eee5554c5a8fa1328e3902b7fc34b17762f0c5eb8f011eee45a45e18ce7219a602c4b791cb192e4c0cd5d930b19062fe47f293172e46504498d8d8512ea12e46b28d1117022c04b7f8095299e3f6caac8cd32d3e648c76093dd26613a5e4b98d5306f62f3cd668e97312e56fcb9194109d8f25c466890c12ee225cc6a99089359a625cc91931f16023614c8895c5285e51cc89597f52ab26d1c76357719eee25a473186e92ac25d52adfc34b12ea25cc8448d53097235946888bf917762f0c5eb8d853563339c866931b32225714b7b93dd17c6648c0ff8fdb19a53a5e67390cd301625bc8e58c9726063c047bb916935764c2c6418bf91fca4c5c5c09acd312e5c8ca08931b179e25d48448d6512d234447c68d85322257149ee992319a64fac5dd8b6f178665ee97e997aa6635bb4998559bb01625bc8e58c9726063c047bb916935764c2c6418bf91fca4c5c5c09acd312e5c8ca088bcf12ee361448b89750972359468886e9348e5584b7f94cf2ab22eecbba8bc32b362f5cc888b012d3d39067ab872330ea216ccfa55f592d6691c0f781f126c63c04114837b068952366b2897119a64c74b589a592bee5844a4652179052485aa64d6b12c224c7499292ed34b2532286ad0d5315657d4720595b92d22e0ccad56c9ad923d52cddd1d125e956e641495b920c53ef6a019910a66358447bf950133524cc2b5fc1ef03e25afaad3d3632b4e5b3ab5fd36306f6551aac2c969039a5612d3acf630ab669d2780c96d348e0dec4b581ef03e24d8caa350e1a1c261e425b987caa830254aaa92c907ca0fa41789540a9d32c04a6e8b8116de259c57694e9368e3c02c14d611305225caa06c7232819602ec0596bf12ce4fac1648f8d1f79602ec059a4733763a5c0ba9ab112d64df4adf839b2ee25afcc9486e90ac220a4ab097af1cfe600cc57869531ce122cd7458af8ac220a43749803348e55841d18e7f328a5dd47a259bbaee25afcd5899290dd215844149a472ac2) (q (ReplayFast.packedGroup 6 0x3c044ba8e0f12e6245cd95816708aa25ac0a586e9348e558490d826125ce2124cf6919332ea54dcbbb977533ea61148509457105e44da9d8d1d12a796906aef94e7270a52d4cfe53a7a74e5feaa78c96f29e252d4b339a4127625514c12d4e528453ef64179320a8f3599ca8e98ed1e6d5ec678086e92e525ec2931d4913636498a763da471d8e259ca3c896b1f7a25ac7808f7712d23b1cb1a8973304a51e47808f7712d23b1c4b385fd348e25ac1bd963512e6122c0fb81f30a3a1ba4ab08475277e697cc4c94312ab663e477292a5050223b447a981b1dbd3ef64b893eb1f1a4efcbc654799e023ddc4b48ec712ce17f428e980b12de398c3749a472ac225dc4b59479219a25dcc05896f2396325c64193031e023ddc8b49abb261625a4763896723ea2e045b692fd30e248b498893172c6a147467386e91f7a42c49ac8d8519a6430498d8d1130523c044b59a47045207bc0f8936306f60d12c14cbf9312e648c9ee982919de336cb518ec0a8f325c441485611232444ca9490b10b960dec04a897528f24ab4bb296729f7b3c047bb89691d8e259cc05896f2396325c641930322d26aec98591f517022db497e9871245a4c4498b96351aa625cc4ba8d65211234447de8f0112d6691c11481ef03e24d8c1bd83449f7b2fe4c4b8d852e4650445dd8fbc9d8f3c04c059a471d8e56d44b5952f348e558478095b52cda25c4d23956130163c047bb89691d8e56d44b596791906325c981916934f25c8c374955135de322c760935b12de472cd5d930b2a4a4c44b259411292a17544e4947f113a433c6a893251a2258447f78d851d0954be4b9896f2ac254bc4e490cf03f23ddc4b486e92ac24efcd2f97a1271e23b447a88e5275e3bfca1a837b254a4372a97c9712a5e65149b494b6acdb249cca24fef9fde0e9c925966ca8ff5c8c645935b292a51dc4e4956112ea35948568d51264a4ca4a3b8d85074e48cc9258d7d328a5d4c6698cdb28fd59e62ea896f1cc61ba448b9a2b1dfe6b848799678ab6b56d4be58971301625bc8e58c9726063c047bb916935764c2c6419a471d8e25ac0f98bf91fca4c5ca929a012e4650444e4987d233e249c9df972d1ac60e9cd1183ef2d0956d64b9896b2f9661f44b885611052691c76389c91e021ba4ab093bf296e4da434c8695316a0decada8f712ed55f2e4b5987d2f964334c05896f2396325c9818f011eee45a4d5d930b1906691c763896b03e62fe47f293172a4a6804b91941130fa467c673912d2e3a3544a0c9a4712d63b1c8cf93bf13920e9cd1183ef2d0950666b18d851a225064da0923135dd5f2eb8e8972b0fb3b1cc05919f1e023ddc4b492a93286691c239952f08ea11bc374956112d607e4bd093bf11da23d447288f72eea61f47639a471e021ba47bb8969233e650cbd088e503e654bcbe5897322663e92c3ed8a312e64e3c9d7828126f6498c7d0837b30fa6282c51da472ac2602c4b78f010dd25ddcbba88d1212662dcd4d8f570aaa518c2939803012e628c4179320a33f691c763896b03ee25d425693bf2d0a0a74c4c51aba232627ab96c9710ac2558437486952e5a339c6688ec119b633bc6418c972e46322c9ad9923263e25c4414896f1a2236148d596111aa23dfc8cf90d4aa5f25c4414846f08ea54bc7a689731f3a59dc21f92789d8f3c043749a472ac225dc7638f091e023ddc4b489771d8e5d7c75a8eb1219625ac9a2930322d26aec985980b12de472c64b8c832e0a2fe47f28d11262e6b3c4bb8f011eee25a4b82837b1602602c4b791cb192e2bb4981916935764c2c6418bf91fca4c5c68890cd2ebe3b1cd99843f12d651347b28b8119ce12e41c996452dd655545dd98cb07ca54945e192f7312e500cb918c8b1d824534a08935b263e58447bf954117763c047bb8969289a4d144bb8b8119ce1ba4c05896f2396325cd23956119062bb4aa8891716de3614ca28bcf19a65bb47bd983aaa834174aa0812b24020d2ad67cd63359e354c6c28bbb2a4a2f0cc4b972328226444b7b8bcf17ad3c264b8856112323c22d67c5e111a23ad47589acf2ba6410cc85570592d6691c0f781f126c60decaa3560b8b8e403abafcec712ee3c043749a472ac25d7c6b289751e023ddc4b48ec7289a3d9475a8eb115da4c0c8b49abb26162e04673980b12de472c64b9a472ac2320cb0595eb2e0a2fe47f28d11262e2c044b584b92dd62eecc65952517864bdcc4b94032e46322c760914d28224d6c98f96111efe4d0c4bb8ce7122e3614ca28e64a68736149a1575f92e2158448c8f08ae0b25d47638f651e02691c114970512d5582e7808f7712d23b1c4bb980b12de398c3749a472ac225cc48b85d5345768ac4b94ec79e023ddc4b4980b12de398c4bb8ec72c165d7cbb895f52396325c981916935764c2c6418bf91fca4c5c66890c112e265646888b81240e54dc8588b6f311a2f3cd6692fd17ae625cc52972319163b04a4a8d852c11481e580980b12de3c047bb896912ee57d47318ec72c165d7c4b98971105233446888bf90dd2691cab0920723fe24fc49e8d8534ae6c0abafd0932ebd5dc678089771d8e582c4b5980b12de691c25c977112e60e4c8ba95df299e688a8bad80b12de3c047bb896912ee691c763960b12d65dc44b9839312e259dc21f837b097225c448c882912de2344aaa990b316a) (ReplayFast.packedGroup 6 0x8a41bd8344af632fe4c4b8b012e465044bd889750726259c28e8b6d1b0a3c04374980b12de69047a5911319a55ec65c092fd2806322c760837b317a1584bd8552992e23c3cac3900d1052158448c89730a32160c2cb95291da21824bfd8e0f2b1e3bd4778921b0d7e3eb2c09d30333ea420cb4b9abb261625d4b1a89732112354c4b391f516da602c4b789771a2236146b291cb192e320cc098bf91fca2c0498b8bbb17865494c4b97232822597466999231e96540c5c08cdb25fa3b04c728e7aacbb147478086e9301625bcd2395611052158448c965d336e630cb1197689e9725ac4ba814b2112602c6888d6515da648ca818cdb1d82500c7ef95ed31963d2ac09c96b348e07bc0f8936306f6551a841d9f51d8e3c04c05896f12ee34446c28d6512ea25ac37491cb192e691cab08c8315da4c0c84190890726383c21f8b8122d26aec5dd930b1786549498893173026602c4b791cb192e320c9818ec71e0225dc4ba90831c1e45a4d5d930b12d667d45dd952526224c5c5e19533072634446c28d65348e5584d958917179e2f5ccef95df2952688c5fc8449312e4c84b91882f06b20d4ca0891172dee322c7609779359653a49798cdd2e7e47e498959dfb01625bc7638f0112ee25d48418e0f22d225accfa8bbb17862f3c5eb89172396325c641930335764c2ca929311262e2e041c98e631a2236146b29a472ac2677c8de8b6f17f24bf4c4b94e9314a5c8c9798c8b1d82504466e97793529604e6a99a4b1d264744be78bf9312e2c04b9192f7302650446458ec132425de449e893f2a064dac66e856112326824979915f242e2dbc28e965d2cb6444ca73565b8a3a596ca03521796023b1c78086e9348e5584576953d353a51a4d3a9216af9f07bc0f897ceb597147445d9acb281a41f2841d9f51d8e3c04c05896f12ee35944ba91cb192e691cab08c8312e62f3c84195df30f62e048b494ad359a4c4498b92b516de4bf4cca8f012106577cd23822906f60d12ccacbf9312e2c04b91999528222f5cc528c8b1d825de4866837b34be2eec98994dd19a6462a95ad80b12de25dccfa8f011cc6691cab099ab92e6245ccd59acb26c161ee84195df12ea11541bd8ebcb35725cc48b99ab35965032841c97733ea602c4b78f0112e636146b2896b348e420ccfa8977301625bc7808973179e35446c28d6512ea25ac37491cb192e691cab08c832606052c22a987b16de5c3cd5d946d26164c4498b92b51c9e0ea4130920117762c04b7297232822569c5fc8fdd19163b04bbc90cd097202541bd9507346a497cb1997f92d6e68249b552b5b01625bc8e58c9719064c0cd238f0112d625d44bb99f512e661ec5b7970f35764c2ca369311262e11540a58bcf122e35446888d851aca1ba487382d305a251745fc8bbb312e2c04b9182611fba50446458ec12ef2433425c80952a0e4ad472f8e09317247447aa97f92d5e3d8cd5f9a97204a6d246bb5083b3be420c0f781f126c60decaa3508397022dbc97e980b12de472c64b8c831d8e3c044b994ad22d26b349889317179e398c688896b348e55845fc989716025c8ccca941117ae62946458ec12ef22eeca7492f319ba6a56b9f8829352a639a8dec96b1d8e3c04374980b12de691cab08229044e07bc0f891bd26c65dd48419824b3bf14742fe9b430cb6677cd8e55a784c2059c22a814b03e251749b195a7008a39ac216587b92de14742fe88bb3686196cc3d59f59d8e3c044bb89750dd225a4cfa89711e1e40343d689730b063fd4707871b274e259acfad9f512ce14744ba8969301625bc7638f0112ee1ba4cf6897307266114d2085830aaa3ef42cc5845b48e602c4b78f011d8e25dccfa89670dd25584c22910119a61584ac79a09336e5974b1195b8a203602c4b791cb192e4c0c4b48b8328926aec9858c831e023b1c4ba897733ea67b44b9896722022fe47f293172a4a625cb9194112112354c5b692fd1a2236146b299232a06336cda88ec0b08b691cc05896f1e0225dccfa89670a3a1ba4ab0984519a620a4d0490e52fc161164b5897512ee67d44b38f01350e2c04c05896f2396325c6418aed260625a45c1944935764c2c7638455348e67b44b983931776549498893172112354c5b692fd1a2236146b290c1308a0b44a2e8bf9312e648ca818cdb1d825224cdd9ab8b08b602c4b78f0133ea259c28e86e92f52697c77959edb62a259acfac96912ea1154cfa95df06f63af2cfac97533ea691c727897733da3c04374980b12de3b1c4b59abd239a334c8e58c9719062bb4981896917065124d5d930b28ea2dbc97e9871245a4c4498b90c1127e383c4b99adb1aa234446c28d65308a2fe4c4b972332462eeca018c8b1d82336c86698bd349257a4af892f3327a2c04a9e545792d2059c22a814b032e49aac22c97512d63c04cfd9a46b3eb25dccf68f010dd2691cc05896f1d8e25ac4ba9abd239a334c8e58c9719062bb4981896917065124d5d930b28ea2dbc97e9871245a4c4498b90c1127e383c4b99adb1aa234446c28d6521ce0b4c168945d17f22eecc4b94032e46648c6458ec119b64334c5e9a492bd257c4979993d160254f2d5ec9691c1e25cc48b9b2b02ce11540a586e90a3a22ec9359acb03a26af2cfdc969044a07c4cfd519392d2059c22a814b0862065c93559ed92ee25a4c05896f1d8e))))) (q (q (q (ReplayFast.packedGroup 6 0xe74900837b0689697e4b3851d270a52d4bd4882f1c02697a719d80b12de3b1ccfa873d348e059c21f93c720ae539471980bf23e64e12d25db1f12e63b1c780980b33ea25a44b586e9348e55840a594bb2bbe0984d2589672af6160c2aa87b728c6661c3fa9238aaf755ec4b4826105a225cc1c984550dd2558488d926d207e3c0cbf198fb2a8a1084caf83871c6248e49638f6334ea450472b557b92d26c7c4b994bb2bbe3c04d23956130161ba476399f512de25ac0a582613496259cae682d12cba1474a99839308aa24d4813957b1c9a5944210995f240238bc7189381110640ecb3d906929226c6c9348edf2556396ca07944b06825e4cb815381b01625bc76399f50e7a3c04374905728aa4e0496c94f4aaf7259cae690270a3a0e4c4b48455029624d4374957b24d638aca9a99fd2a2e52c4b3d9069127e65aca4890c336362434887914b1e6e1b2cab28ef32dce44a2d25c973072625a422a896f349610fc80499eb2b0a446cd3a97bca9770e4c22a94bb12ce1474cbf97a9105e697c700cf010dd23802d2fcf01301625bc4b3851d0dd26904d2f8ef2b63f3b1c780980b12de67d449a89690e7a25ac3749a472ac23cecd8f8917107e3d0cd0187b7127e61348c98ead367a6914aef82d304c2435c8e1900930da46441de83bf23e638bc81b9274a1af25bcc5b92a128aa21843cf9134b48b602c4b78ec71e023b8c75686e91e861cf4d239a4521ae393c9009484b67b3c044b491931d5a602c4b78ec733ea6c7c49a9a03127e6b6c41f89170e7a1ba4d239561367a48ecaef87eb24fd48ee7638f0133ea3cec669980b12de472c64b8c83260625a45c1944935764c2ca929311262e43046a891931ac66c7c3db984d28ea24d4d01893f1b0a44b4688923b16de4bf496599232a06336cb5a8ec0a4773c04bd4882f35b620fc45d923b35e60dec7b85a459e026b6c41f8ec7126a602c4b7873d34465474d2292a12e523dc4d79519392d2602c4b78f011d8e67d4d8f87b7309a51d479d8cd31b0a3444576930317065124d5d930b12d6472c64b9a471906383c6a88bbb1786549498893172182464c1d490a505a66af4a2e8b6f17f24bf4c4b940332463b0498e8cdb2bee5ac4b08950134b24bcc5808e1127614296d2391931c9e3b1c78099f51e76334cc05896f2396325c6418aed260625a45c1944935764c2c3748f43363e1edcc268bbb2a4a4c4498b90c11786383c6a8845528ea3614688896b214a53dc8c699fb28ae2fe45b7989725fa648ca01931d1d8257dc66d96b12c225404d2c92f3160254f28c9cec71e0267d479d8cd3301625bc8e58c9719062bb4981896917065124d5d930b107e1ba47a19b1f0f6e61345dd952526224c5c8608bc31c1e354422a94751b0a34444b59a4721ce464ccba82d305a22dbcd7a945d25fa46345fc9403312e3b04c918cdb263a5ac4afb96112a0269649798b012a7967d64b58ec71e02602c4b791cb192e691c641930312ea3614cfa81f3074e2fe45dd932725823f9498b95291e1e5fec4b48b8122d22f0ca929a012b1e627cd23980b12de3c0476399f512d625d41d395292ff625a4ac78aed22d24c0c5dd93272a4a68045e18b81277e3c3c4b991cb192e07cc5fc8c8325823f9498b89c91b0a688c2288449256e5f3458084871a22630497b91aab13f259c5b691f525fa3444a01989eab1f25c42b088291e1e1ba4ab0846f2b0e563cced8eaf1d661464ab29121320e49e2bfdda4712d667d47808ec72a524efc787897312ea0e9c37484552b92383ca19900d0b065feaa94d529348e25ac9df99f4aa53691c4b599f512ea2724a9483a7256e07dcbd482fb2b156d0e37495610a3a17f42eb9b4335964f5432d882f26426c72a94d80b12de472c64b9a4712d667d40f98bf919064c0c5dd92c11fca4c5ca949169264e5494d00972328222f0c78089691cc62e046c289752ac211bc7e68d112336259c5b6963523ea66ac97e8d53280642246458ec12ef25234c05896f1e0267d44ba896b348e11bc7e6952912d207cc8cd89672f520d4c1ac8b012ac2398ccd591f50bfa58d45b68b8117762fe41d389c90dd22bb4a9e9a9d16262c44af691d1022245040a1925b2d8a6bfc17782151d3152369798cdd291a697c9f5519bb3ea25d44b59a4708de3f341d381f93446466ca539645275d466ec05896f1d8e3c04cfa897512d6691c2378fcd2a5225a4bd48359089211441a991171a22472c64b81f317f2320c9818bbb25823f9498b9169264e5494d0097232822398c5c083a71b0a3594ab089731aa266ac5b79aef179e322c76094e916025de4979931d19ba57dcb5896112ea6466ca0a9b4728d264ecc4587ad216d622e763980b12de472c64b8c8315da334cc45930521da4672a0acf01301625bca9489691cc62e04d23896b33ea2eec0f98bf91d8e36146b289752396325cab08c8315da4824c738cd325da6964a0a919d2be64bac9e99786a1db433497553d39c1a4f4aa94cf0133ea25d44b59a4703ee07e44e486e92a52691c4b599f512ea07e42378fcd21da6862a94d0ad12e63d0cbe359f592ea3b1c78086e9301625bcd23956112ee67d47319529260667d4841969735764c2c4ba963512e642246a9896723ea14745b6980b12de36146b291cb192e320cc0995df17762f0ca929311262e5ec4aef8f01348e) (q (ReplayFast.packedGroup 6 0x3d6c80794e69fcf2bb49818fe722d26aec9858b8133ea3b1c4bb980b12de3c04d8f8e631602234439e896b2396325cd2395611906651c8938d632c0a41a46c296bf17f23f9498b968117762f0ca9298972e4650447f885830aaa518ccc387f528453fc681390512d063fc4a70902d0c662f3ccb58717127a24fc66992e1172e2f5c7ab95c732465fccb4f8f631d8255aab40d80b12de472c64b8aed26063f9c8b49abb2616320cd238ec712d667d4d8f8f01224e5afc5fc8fe5262e36146b1873d11a2651c5c08b0128aa5d1c3cc8f63231a571c5dd8bcf359a5a0497b91192fe6625c6458ec12e465de4a08956aa54741442aa99872546605aab5d31d17763b1c780980b12de25dc6889b1f33ea398c7c78d5312e62c048e58c9719062bb4ba792f319ba5ac4a81956b30f24bb47068cd3234659745b7512792de398c7c78973087e25dc49a88d10e7a55841c99533224e446c91082d124c60f8420584311c9a4ebc9008f5b1c5e38c481388950bc641a47a99229292240a41a09823281d449e4b78e631f1e25cc21f8393224e25dca99873d11a2651c374956121d651541bd97471066156cd3a90312aca41741f08ebd08620b4472693af240238c41a58e1d04a2503a931c973087e24d482e95650256403c9b190691eb6409c9318f52a44325ccd11842b07de39349bd920124413f9e7809b1f33ea3b1cc05896f1cc63e3c4b98fe72bbe52ec7568e329fcf059c4b5980b33ea3b1cd8f82611e0225bc7318f8f12e610fc4bb8d111aa62c04468873d0dd2472c64b9a472ac2320c5769303328e48246c28e0f1dc6358c75690eb1c6651541bd974710660b4c3d087991ec6156ca2e918d2b8e2eec8188bf9179e3f9c8e7932717865494ab28fe517ae625c98b96f72e46322c76094112ef2565c5b78fa32e9e4bcc66e950330f256340e6803f2ae6388c9275b1f9d8e6c7c78789731e02602c4b78971325220a4806897712d225ac3749a47277e0e6cd20900d12ee3b1cd8f8f0f12e6691c4b581f912d2059cda55a4192ce14749c29113296a6904cfe96b920064a32d8fcb8315da6c7c5b692fd12ce602c4b78f01201a25dc8e58c97260625a4a249abb2616320cd23896b03e62fe47f2931717765494d00972328222f0c0fb81f9139267d437490cf12e63544b3a8f4319a6361468899232f8e4a4c7609ab928062c0473a99bab63f25ac4b4980b12de3c0480689771d8e691c4e490cf363e3ab41308b011aa225cca3a91cb192e2bb49818b8328926aec9858c8303e62fe47f2931717765494d00972328222f0c0fb81f933ea1cf49df951d20ae0deca7296652312344405f83591b0a460489f92b7300e121466998c132464bdcc1b9292aa3b25a40b391c32a3a4f1c1d9913f2d9e011487e5347b01625bc7638f010dd2691cab0945506f640947b89346b63f25a40b3896b201a25dcd2381f703f25f1a806d9f51d8e3c04374980b12de24d4806980b12de3b1c780896912d6691cd8f93bf362a6c7cd23896b03f225a40b39a5f348e6c7ccfa8475301625bc4b58ec71e024efc4b481672a3a63dcca189350e7a6b6cbd4882f2542691cd8f896b12d2059c0fb81f92f8d4a8675692a120ae20ccd795a5fb69625cad8ac967362a697c4b9500d92e24034c9499590b06650c813968cb63f3b1c780980b12de3444cfa8935260625a45c1944935764c2c39e896b2396325cd238c83363e25cc6a99a4b1ac63ab4abd95df05a60b44a2e8b0117f22eec1308fe51786549498b98972e46504493f980b12de472c64b8aed260625a45c1944935764c2c641896b1d8e55ec1689a4705a651745fc8fe5262e2eeca9298972e4650445e19a4b04c22c046b19b1f1aa625cccfa956128ea059cab791c3201261b48c88d8525ce393c7368e9323a253849008e2f1c624bdc669940332463b049b58d75286e61e4ab383b71e4155bed8f8973087e25a40b39475301625bc8e58c9715da4c0c5c1944935764c2c641896b1d8e3c04abd82d1348e0b4ca2e8bf91fca4c5c5dd9525312e5c8ca088bc334963ab4aef82611602358c6a98d1133ea1cf4374956120ae0deca2a88330f3e1e648129209231a3d8c2ad92f72062500c6458ec12ef2565c5b7953d25e633746c29503230e02540e6956ea4ff259c5b6851d2cba4bf46c28cd3324649fc98e8cd315da4bf45808d5312e667d44b58ec7301625bc3cf8799204a48248c68f6325ea6ae4760936b19b6461cb589a9d2d4a55aa93fd45524fe23244668387106254d41c3851d04c22eeca2e8bf91c9a63ec900803f03564b645ca8779280623047608cdb2fa6540aa9ad5351c9e480470a92d90ef22304be9980b12de3b1c418930312d22e0ca249abb2a4a625cc918b6d25fa472c64b930b19063f9498b972328222f0c6889a472ac2540c66d87eb1d82674ca0194ed237154d6c05896f1d8e1cf493f883128aa233446491c312d6691ca2e8bf91776259cb2e8cd31e0214745b68ff92a6a1de48ad92d930162bb4981896917065124d5d9525312e648c780896f1b0a472c64b930b19063f9498b9723282234444b58f8d24024bc4cd1950301da336c58897591d815f4ebe99a5734b6461aacbd80b1d82320c64597791aa625cc780896f12d6597430f8d8526d654d49788f8d2b2d55ee780896934963ab4d8f89731c66697ed239a5f1c9e) (ReplayFast.packedGroup 6 0x1474a3d92fd20ee61c46a9922d26224c5cc7289771d8e3c043749a472ac264a4a709113204d639666990c1177663947a099232a06336c760940317f2089c0f781f126c66814aa3521992e25384cac9219109e54da771cf0112d2383c6b19a472ac2602c4b78ec712d667d4abc8d8526062e0ca249abb261625dc49a9b331d623ad486586e92396325c641843f02ce3b8c9e382d328ba2fe45dd8fe51786549498b98972e4662f475a8eb1122e3bfca8258bd9aa662f4cfa93452dee2f3c5eb58bda822322c760924d31794f1e9e390490855383ed23980b12de3c04763896b33ea55e46c28aed260625a45c1944935764c2c4bb9b331d623ad48658d111eca472c64b8c8307261154707896716da67b42e8947b25fa354ca1998712bbe0b4c168922d28ba4c445fc8bbb2cba4c5cc4b940312e2334c86099231d824c7466d95f72d625844add91a11fda4bfc8d48d7d271a355cd2c92f316026a74a9e95ed2d9155e64bb99f51e02691cab095791e0267d44bb9a472ac253fc6698919328953fe78099f529fe4944d15980b12de3b1c4bb897507263ad475895eb1aca34444b591cb192e691c9818d851c1e5f3c8b48bf917766aec9848b012a4a4c5cc4b90c13246474c48b8ea535c2532a8e9cd532a06336c8e98ec0aaf325c448c9944b45767d4a7f8f01301625bc73189770dd2691cab089730baa245cd1554ff9e0225dccfa9a472ac253fcc05896f1e0225dccfa86e9348e5584abc897512d23c044bb99f50dd2691cab09a6d12ce1744d43990119a56a1ec05896f1d8e3c044bb897512d211541c999f534da259c2e8943305a2472c64b8c8326062e0ca249abb261651ec5b692fd30e248b49889317348e25accf68d531d6a3ac4af58d851aca34448609a8728ba2fe45dd989728064162abcc9732af2175448b8759345555e64bb8ec71e021ba4c05896f348e55844b9957919a664a4cc891cd34dd55e678086e912d225cc7a19a47301625bc763896b12ea25dccf6891733ea1754a3b8d511b0a4c0c5c1944935764c2c22a8d651a224d148e58c972ac2320cabc911b177668ac5e19525179e57349888bd716de4c5c7a0995b21824b3aa7fc97112326512a19c433286653facfada4730163c0476399f5363e3f9c89c896b1e1e25cc4b893bf03ee0decc4c8f71315d3f9ec0599f5363e3c044b78e6312d6691c7f389c9256e602c4b791cb192e691c4b58fe703e62fe4641930317764b047f29317264e3c0476389c933ea6c7c73186e92ac25dd486789731aa2424cc7487572642539c6888d852a6e20bc2aa8e0130061474c73920916de6bbc669970f1d824304a929a0132464a4ac74cf0133ea6c7cc05896f1d8e3f9cd23896b13925dd48678973212607e4468873d0dd25584ca3920931d2156c7e88eeb356e3e34a9b8f5f277e4df49d7934720b6446cd9f90e4a56f259cb1a851d12e6433c95490b1277e3d4cbd4882f1c014826c05896f2396325cd23896b1fce07cc5fc8c8315da4c0c5dd92c11fca4c5cab08f011d8e2724bba90cf12e66c7c73198e719a643049048d51264e2c041d392b7249612242428d85368634445b79aef277e54ccb878ec134465ea4873952519b611241a98b8134022604c609923321a54f497994c8aeeb602c4b78f011d8e3f9cd23896b139207cccfa9b1f11a21ba4ab089352552650c9a093bf11ca23d447b97a92eea20bcb419777301625bc7638f011fce67d4d8f9a4712d64efcbd4835306b220bcab081f30dd2650c23a9a23268223dc47a88e5139254cc82e844907e2424ca65855528c638047e8967d2ee6600cb8480970eca418cbcf9751338a260487f821d1d315dded23956112d63f9cc05896f1e021ba4cfa9943363e07cc9a088e52eee3b1c9df8475126a2344731873d328e0deca2a922130163b1ccfa896f363e2344d23956112d63f9c78086e9328607cc9a088e52eee51549df97a9105e5dd449f893d11ea11d449a873d35e653c43208894a44325cc21f92212c0a41a44b986e92ac254ac21583451c9a3e34aa292010c820a049515683ad06628c2aa979512e53f9e4bb8f01301625bcd8f8e631d8e67d439e86e9348e55847f389671ee614742fe90b1127a24fc83496970eae287ca7395370aaa661c7009709104a1d8cc04914b1eae196484590f9355d5a5ec05896f2396325c6418aed26066c7c7f3969735764c2c78099f51d8e398c7c7897312ee51b498893170dd2259c858851d26b2334c86090691b0a3dcc49f893d23ea2db46888d531602234439e896b348e5584ca396bf28362fe4c4b99232452602c4b78ec733ea1cf4d8f88d1328e259c28e8f011cc61ba4d2395611d56160c2aa9463330e3804bc2902528465d1c7ab88250df2421c3ed90f90eda4a6a914cf53245265ac38b8393231a358c7ef93732a0548a6731897712ce42c483485fd0a3a3e3c4b989350dd2409c7a99229363665aca488717121a3b7c89086590cba41ec8454fe79e026c7ccfa8ec7301625bc7318f8f12e625dcd238fe70eae4174b418f5b300a393c1ce920123ed6016780980b12de3f9c3ab9b1f12ee3b1cd2399f51cc63e3c82e96052a6e1ba4b4185552e1241a4ab0998728c63d6c50f8973087e1cf4b2993af05024c84c0b882f30063d5c3f39804a0bb577c4b9843f072653dcd1183ef07c24dec82e93af2aca))) (q (ReplayFast.packedGroup 6 0x42d44b64ed391f223dc4728ed3216a602a769d22d12d95c3eb878f771da55c3e5b78b8125fa25a4981970f3576602c4b38ecf057e339c7d98bbb2a4a4b0cc5486e921923a8c5fc9309312e2c04b0b978d2f5202fc05d911912e23344417913f229a15848ff9803279a43044b58bcf1cfe53a497d99512ed265149d18d631d6e206c8958cef322a432c8338fc91aa63dfcc6bd7532b76635a751d0b53015432634088f711ca48b6c0598a9057e585cc6c52c3b01642d44b64ecf9d9e3ddc4b4980b1d9e0afcb7e83b3076a6262b7ed80b31524f3485a96fc9da7602c85a896c9d9f602c85a896c9d8b3b1473d5199a85e4c3467d8cfd28e633bc410988f23326182d9ddb3b300620acbd495df1ffa3b3c76992c2a0cf25c44939066b1e363c4c30550bb5c62074bf253a3992e4e8ad52c2b73549635e98f98d72a154936340924ca8934c0ca249168b5534ccc8119aa8b2ef35fccbb53019afa4c02c6bcd7d31ad4c7e6be9976a8d73614a3551a19b0a4682a08d411263d4306860931ea637504498d5871b0e248b295cd2b9301553a6a748968a27344e48644ea79d4e3a8a987d30f22114c2698491089f67602cd1b8fb2a2332eec5b7970f178644644b351bb82e246ea7d9d80b1f6642d44b64fb392d63ecc4ba90c9074e12bc4b8980b2d0a0afc14e98a9297239fcc6c8f4d1c0e61da7d9cfb312ce25ac80390c912e21ba42b0919512e607dc4ba96393015401ec0582bf1f66259c4ba90c9074e25c4374896b095e46c4803928512ea43241d3896b095e25c48038fb312ce158437485d70d2a25ac340901aa50b25cccae928512ea43241d3896b0d024012942d285105e5ea2942d80b12e610f44ba90c9074e25c42b0896b095e4a14a61981707be101c92386950ba2405c7b095129f6725c48648fb312d625d43749561301607dc0fc901528563d7c22294f702ea0e9cd1185611cfe3dd4c8489729eeb25c42b086e912ea602c7ba953731b22884bd4882b2c265432c6cc6e912e2158434c869531b25e9a7d9c97521920e9c4b584af1f6625c480391b13016158437482bf34464074a5c97a910566c24bd6961d2c32600c4b990f32a6d3ecec0589751e1e3ecc4b95195aac24652b1cd63930ed64365ca8b97321a458a864d0c912ee46dc4ba980b057e46d44b898092e1625cc1c996932932602c4ba970b12e60e4c15f9149257d5c2e8da8f0f236d60264ba980b12d260244b9897721921a048da897112ea602c15f89692e1658644b351b5b0160afcc8f542b888a4ebca7b580987264e42864c96d312a602aa4cc9670dea24643d6882929324324c04980b0ede3fd28f5c6590cba47aa8dbd1b717f225b4a158cd1236a46fc6738d6512ea602c576930329f225cc6a990891eee34445c09169160236147d9896f192e25ac5e79acd2dc64becc4b896716da44248fa92fd21825a8c764994932824c7cc7195c5368e632cbbf54f992ea25dc8da91b712d6602c4b6868125f658644b352fb857e0dec22294f702da4a94c3b51b7b0160dec06091b6a857585cc0551b592e2585cc0551bf92d23ddc4b6896912ea602c8df897308aa05f41c991b4a37f25b44b48975301611540be91bf236a0ea4a1592fb12ea25b4c0594f92ac258644bb54f9a9f2259a97dc97512d211544b6817d12e2602c8da92fb1f5d602ec05896f1d8e3d0c39e896b348e55e4cfa8eb51d623c04ab099ed258223442f0985f1fde3e5c4b88e7f32893fbe468873d1d6a3ac42f0985f1cc625cc2ea889d1fde492cbd19ae127314b06d23980b1e023b1c4b599f52af23d0ccf6896f12d24b041cd8f97277e25c49c28829296a10fc99c896733fa1c6cd2652c19b0a602c4b791cb192e691c4b5957903e62fe4641930317764b047f2931733ea25a45c1944934f25c8ca088f011d8e3d0cab089732cda334cc9189730baa22747f795612cda3544cf693452bba3b046889292b3db07cc374896f33da23442f09679268223d47dc59ed926a4efcd9984750e7a1ba44b499ed270a52d421f89670a3a174484f8f7928f13d0ed23980b1e0225accfa957912ea3d0cb3c89c92ac20e9ca2690ad12e239fcca2544d9b0a55e44ba9a4730163c04763896b33ea3d0cb3c944d1aca25bc8e58c9703e62fe4641930317764b047f29317268a1ba4ab089731aa23c3caa894772cda2dbcd778cd32e1e322c76090c119b669e4ae48bcf267e2e0498e96b125fa4c94c3493292e9e48cc9798d7d25da475cba95679a4a2558423a9679249a4efc4b98971087e536cd11937d26f60a041ee96de9e87691c4b595791e0225a4ae4980b12de691c4b5957933ea25d476399ed1e015726ae4897503ee07e437489731e865f1acf6c47512d207dc0fc9561277e1154cf6925531ee25cc48b8f10b3db259ccf685d1286625caabcd9f512d63b1c78086e9301625bcd23956112ee55e4d9992191cc6234492885e122724124be7905112ee25bcd999251087e23448248f8f0bc224d439e97411c9a48049b192631eb622acd985201b4460fbc9bd920106f60d12ba0d4f708620f849315051a0a25d042c196faa43325dc7639579126a3c04c05896f348e558490c8f0112d2383c7568d63348e602c4b78ec712d667d4abc8d8526062e0ca249abb261625dc49a9b331d623ad4865873d1a224d1437491cb192e320c771896716da) (q (ReplayFast.packedGroup 6 0x6a3aa0ed41d287d508e4b88f4d123225bcc1590252846515429392d933314d769b0935cb37f66fc4c15467a236519a983c96f2396648c6418c972e462e049838fe5262e50444b49333324a502c8cc96f72c2251f47bf98ab2f12618467d8cfd28e633bc410988f30d2386ab5dd47d2f1325bc8e599af324650bcbc44e1b9c365aec85f52c592d64b14b9e8e269d4f259c8498ea7353d389e7138967358e25aca1089712e2659d2a10c96b28420b4c9a65421816e5082713ce272da225a4d63896721624b14a9399430d0225ac4b792a924a247bc7a9905730721a044b386e72da225a44b98917107e417a82bc97112323d342ac94052a36415c258967ea0af25bc468873d30b21f6c2939056b58f4b144b5973d1c4e4b144b5897503e60e9cd63960312d64b144ba84af23fa59fab01d2c52a4e25ac4ba96032b7a25ca962ce2712d602dc962823d02e20dec969920b03e26bc2962d52712ee4b144b8945d12de6564b68896b12d2259c858825706f60254b6b8fcea8bb51740b8823d12d602dc969920b03e24d8c7d8545d92d651744ba84b912de586c8e58c83192e549cb688b81295a2f3c05b896912ce2db48fa953f35da6b349889317344e5b44b1a8968b44f25cc6a9825706f602545809a2735ce538caaf954f324a52bc96584492e46445c4b5809504ae089cc2a91d4a22f2eecc34911705a667fa88bc9752a66472c64194f70876445cc778d112d11586e05b94dea8bb25dc9628971123225bca93868112d602dcb6887ad28ba24d4b0d94e132ae58b44b992e70da21b3cb50823d02e25f3c90556a192d223444b8891912ce4944b5091ef204d5176962897712d602dc4ba91fd047a05c4a2e92c512e225dc3d697bea8bb25cc1c997cf2415409ec2c9026a3fb25c43d68919305625ac4ba896f2a4e1a0405b96d112d2259c92886e7330640948fe95df05a20b4ca2e825706f6025490696d934864d8ca2a92e52c764b441a588d50ac6498435293650ff660c28fec9710f5a2464c1596d112d249448128967016e6b9c1bd8095020a47f4d2199990cb64e6ab6ec9752dba49eaadec9670dce56f293dd27b26a556f64b396d12b7a25a29a6c97703e640149a6913e9c3742fc70d8cfb25de33f2a93c96b016e549c86982d105a667ba869c0b712d6549c86980e9068d669e2eb99a6aa4f25ac0c380b735ce662c04a92412a4e51740699626a5df5fd4977881b3519672ece58eb11c154c36673942f261a51ccbfa8cef2ab263c2d4fda9f1ea5382e6738cd112e250bc9868e0b30cd52be4ba9141072652bcd14925cb3973344ce5947d19a225c4a17930d1f0244aaa0ec9670a36196ca0e999d12cd437e5dd8ec4b33b146ccce568992ea3594b44908921be325ca3e50df99ce437ca0895bb2c224f749868cd130c5553e9998b8112d2259c5b691f5324a553acd3c8bb0e4e669c9b291e120fa146c28a9361288a3ccc89a56d192d665a40be80b72da248540f8936304aa414c0748346ab7757dcadd539b8a364a0a82fc9730bae417c45d851b273558b6361962ca16b42d4c055833b0664cb47bb99f6a65b4cb44b791dd12e2380ccc659f7a65a25bccfb896c9c074cb4701896ea3bb4cb464c980b12de47748b4930312d25e945fc96e3262e2e04a249525312e25b45e7896b1a223ecc4b9912d1aa233444b88ecf12ee339c5dd924d0ac2502c8cb896716de4bec97e8d63314a53bc86095f7265246847f692ff263e5d4cb08942f261a33ec67e94732b2233bc410988f2e86385cc3057a5a65a5e944b755bbaea656ec9804e03b016380cd415789ac226184bc44fc9a18233bca1795f7217e3f24aa99446af4b602c15c97a4a65b60cc99696fb12ce25b47bb89691d9e25dc7d990b10dea4d644b85833ac2e602a9accfb30a3a4d62980d31f260260caa23d8ab288e358c84493e2adf742d4c05578999de42fc7bf98aaa65b4cb44b896173015511ea239788b50761dc1ce9a82a65b25acc05932d2df63ddca149797343e51744b656fba65a602c15f896b1d9e25dcb7d89190ac211147d9896911a26b54c4a980ab5ab25b4374868135aa4bec34c983d02da61dcc5497a9245a0e748bf8e69105623ac479976b22f262dcc0b583db0160afc222842b307a0e7cc3b532d92e63b3c4bb980b265a25b4b0b86e90d0264a4baa532db12a602ac55d8ab265a46847f692ff263e65dccd49470adf75bec7bb9a7b12d95bee7678977301625a4d3d896d0dd262a4b7d5a7bb0160afcd3d5789a3424c7cbc45657acae4c7ab87d61131335d4c98f4ecfb0160afc76783b3076a6262767cecf2e1e602cb2796ef057e0ddc7b88971354a20ac7ce896b017e4d247214f9d92e2158447288f911ee3e74cc08ecb30160afcb078185076a58544b9961927553b2e765896ca757259c9d591baae1f5c3c7bb980b216a25b2cd4d9a91aa557f67c595fcb577575cafe5449a892575ab87d70f0dea4c0c8b49abb12d247d47d98b81192e3b3cc0582bf1a22339c5dd95251da64b0cc548ea317f225ac5e79309312e381ca0592df0dea602cc54896b057e585cbc697a9017e02ec4b8882f227e158473f959d279a5c9a96fcb6d25be615cb0b978d06f65ea405f80bb30ee45344b88cd1105e44fc95285611cfe4ae486091ff279a358c8c79a1b2c22664c7758f7f1aa6432cc6b52c3b016) (ReplayFast.packedGroup 6 0x4f2cc055461b0160d6cb8c536792e2602c1ad9240a18f602c057996912d242d44b68681328625d4863893512e652949b3946106f625bc7a6891934761cf446894230bc2513cc76957f2136576c47a8f0b0a524f94aba50c792e60e6cc0590b512da650c4ba996912d252949b3946110524aa48638f4d123217f49da89670ab210fcd6e50c792de0254258980b12e6650c4ba996912d24d9ca30882911a265441bd80af1fe63d3448c98c9287268ecca38f57218e1784ab19467304d650eca1980b0592528aca1d9431c8a65a44b4980b1cde259c9ab88f512da1a047df897112321b9c82f85fd24a23d347448f8d1c72537c4b783a72a665c641bd882906be669cce8982d2fde5074a1e90a1296a3d8481e956527664992ca1cfbf12e23d34722896d1d123e34cb48969301639bc4b784af06f60254bc6882933a24efcca191c327de3a247c6980b2f1a650c2248fcd2e320d7c04a837b2a6638e475096d2a7df25cc9f78e870ab24ea49da9a2f2a85650ecb4980b1c8a25b47448f8d2f1a3f341bd99d12e320d7c7df897110520254a9989191e9a38e4a6f994312d239bc34084af074e3fdc7c6860b342652d421f9a3712e63b649b04ff79fee4ebc7508e8712e66a3cd1696d31dfa6a1482682951f0a402cbe19124a75f39144b68e891f1a65a4c05978d277e0b4c4b7837b33a23efc4b8882933165c6448c8f4d29be25a47378681095e3fdc9d788d513ea68b44b993ef25ba158cb5391312d1e3fe447a9a36a75f3a247c6996930165e349df837b33a23efc4b88829012a3d3473784af275225cc7448f8d30165e349df971933160e9c21f8431275e038cc8e4e87b0160decb8c835f2a6602547448ea11f1a5e347e693bf1f7e25c4414998b1e9a38e41d393ef25ba158c3ee913132a24ebc7439ac2b45b25bccb4896913ea2354722896d1d123e34c05978d277e0decce88fbf12e220a4cc597192a6624647a68681095e0e9c21f9a2d275e64742b192612db64794b5390a11ed21b8477e9816a7530dec4b8980b12d225bc9f798410ac615649d4994d223614a47ae956926ba51927dfd80b1d120d6c7df4e89b2d2602ca30897112323d34057978d277e0b4cb8c835f105e4e54cc5809506f654cc4b48e4512da1a0473793cf12ce12bc1d38ea11d1265347a8856300ea034c7ad96db24c264649e89b0921421c6c4b998cf276a10fc77e8f6d241e41cc7fb84312246499449f86e1031a46cc92b914f1c415a9eb53968532a23e8440f8817337d3a26cb4980b015e5e347e693bf2e320d7c9ca953312d239144b686811cde4f3c4b384af074e05240b69ac31d12491a737cf95015e5c641bd80951cde451cd785a17b42e25a2750cea11d3e54529d9d3b3228165f67ca997cae4725bc8e58c971906339cb91931b2822433477057edafda542c40c9ae2aa175fb4a8550b5a58a42d2722d2c5301565a6cb4980ab46f20bc1ad93fba7f625c2bf7d7ef28754fee4b9872727f55aee64b8c83262e5aea7fcd62b275e3fe2bf6c813102a5f9276cced927ea5fb27d9cb01266565a6962996912d9602ec0582bf1f663e347d84fb39f6642d44b64fb3b0663eccd1b89771c8a3cec4b987ad301624d4340891933a64e44b0b991f227225a2c8fd80b057e647a722c97130160afcc8f5a37b46e602c15f8e45074e25ac4b8856130663ecc8a48e45346e1ba4c0582bf074e25c42b08fb31e1e10f4cae83e12c723914d1b83a712d625c42b089272c625752b1cd6390d023d3448c98172142522cbd45639b01658e44b5514992ce11148a49a2329ee39fc1f781752f5220bcd8491b1144207e4b109164ac73381cb1c4f0fb46e25cc78798329c8b25acd1b89710ac260cc374980b057e3914b61839b32ba39fcbd498b1105e6c24510877122c95b0ed1b98331e1e25ca722d61712de3ecc722896911a268dc85a89710ac21ba4c19873d2d8656047a6891911ea55fc2f0951b3676405ab61d617346e39144b885610dd225a4b61896f1f662344c0582bf30661cf48ca839b367639fcbd498b12c3a20bc288861d0d2a400cb88901929163c64bc5519592e6465480256c3b46e25c42b086e92d86259a802d80b200a381c1d998769c8b602c15f8e4533c225ca722da371e1e60cad1bda373015585eb0b90b512d9585eb0b8e452c9e25cc1cd96fd34a1593eb278f0f3065593eb27980ab4a325a4c059a512c9e25c2b0bd617216a25b2b0bd8332c2e3914c0598d912e220044b582b90dd2156c71d983331b23c3a71dc973073639fc1be8e3b0ee24dd2c6cda373015585eb0b89710ac2602c15c90b512da1ba4c6c97af30056366b0b98d930163914d6b90b512da0ae495e897312d625a41cd93f132ba1ba44b885611cfe3d14ca286b91f563c1cbed4f45ac2e391495e897312d60e6c7a29832b0075ea44179802a57b585c7879832ac2f593cc0558d9b0160ae4bd7896731b225c42b086f52d856366b27980a9c8b3eccc19897730160ae4722868131b2585cc0558d992e21eb448c94e1109e2134a9b98d89c8b42d44b65addb612684a8e4d2c512da65a44b491c935ba456472286e10d424af4c8192b2ad53259cb54908b103247aa8a4c3b522914f769ee99cab2ab02bccaa59cba8fa339cce5516d9f2a45b2a1cd43912e139164b4912b1c8a4be2737d2d5011e39bad47c9750812)))) (q (q (ReplayFast.packedGroup 6 0x5944c0580af11a2358c6888cd1239653848618ce712d60decce898f9250e5d8ccdc96a326964d8c21f812b2d7620e4c6e906f22b24d3c70f91450a4e619abb1d7630856599c21f93fab35f65a45c08b6f2a7e25a4962896d12e2636cca190c7317e1564a8d97ed35da2fe458099252d45410e962896d12ea4fd44b88fb131b6431cca1980b015e25bccb4896911a2358cc5f9ad31a2233445fc91cb1702325c82199af301602bcaef9b06b35f25d4962896d27ea25c47d898db218e650ccd792c532d24fd44b8936712de6564c5f896d12d24184d4d59af960225d47d8980b015e358c6888ce7307e0deccd7896f2396325c9628bf932d22e0458093333576320c7f2931719ce42d46a9897312da4fd44b898db218e650c4b488d1317e3344c6498fd2ea61564a8d97ed359a625cc91972327ba57dc994965732d22c0499992c517f22e04c05896b2d464724c928b6f10521474838575392de4b14cb4936727ea25c4cac896d353625a2cd7ccfb216a354c9fa8cd112de472c64b92c517f265a45c093333576320c7f29317335e57dc4b9896d12e2636c8639943317e25a44b59acd312e648ca1796112ea6643c97f931f1aea35dcc7e88a910f2106c20c8f630abe3d54a8d997d23d63eb2821d4e112d6430c6739043295a60fc1bd958d19063f9498b99d131e63e84399887d062e35dcc648b012fca408c999946d312e648cc7c96a32d764f748ac91c91aa61e7495358f392de472c64b92c517f265a45c094ad19063f9498b93f512e225b44ba837b31b6431cca1980b015e65644b488d11ac662fc6688b0120464ccca3698972e46648cca398f327ea5efac79cd532bee63cc4b99519261a5a8cb088e0d2ea6461ac79d3f519a2648c4b791cb192e4c5c673996912d223444b8980b2d764f74c7991c8b1f34b144b6897131b6431ccac98bf2a3354642ac951b16026564962896d32d22e044b49519324a3aa45b788292a6e1474c7c998f20e21be479a90aea30f461cc879832b3734fd4bdf8972a0c365a44b4896f11a21cf4ca393f512e24b144b68fc530b21f743fd87ff255e41827d8d2c527ea25c4cb4896f12da25d4753995912d23ec42f19a9a9f634b149fa8971301665a44b7896d12ea3a9c4b4958d32b24ed40578fb133720d044689345224a3e5406e80f6a68b602c0578fb133720d0488d80dd1e294e569fa8971258a25b44ba9ad325ce53841bd980b307e339c4b7995932d225a44688d631a2233445fc91c705a64e549a2960b366647cc7ad8bbb1f164ed4a6b8f532a4a2f3c29498971602460c5b79306a72b4fd44b892c512da25d4d6992e729c20decc0591c7084602bc1a5835f12de4e54c1f8c8332d225a4ac68ce732b223446b198bf1a2233445fc91cb17024a647d0831d062a410c7409811244e3a9cca190c722f625acd85990d29ae6aec7f29acd312e3a74a8c982f2d463db48e496baa5334fd44b892c512da25d4d6992e729c20decc0580af06964d944b799d132d225a446898bf328e25ac94c9043316a50e4c0593f512e24b144b6897535a64b9ca70837b015e0d2c1af91c7084665a44b4896f12d66c2c688983f33a22344ca3912b2532671c82198b52a1e2fe46418b81295a3f945e78ce71ac633448e59a3b17765f448588b011f662dbcd66940b324a625c73d96baafa34b14cb4896f27ea25c44ba995912da6b4cbe88968a3d74b145fc99692666408ca36989712d24fd44b897ed19062e04a568fe519a225bc8e5915923d65cd4b5d51e3a58a25b4cb491e30d7a4ac2a8ccb01258a25b4cb48b8112d264945b790b13535535e5c08b01355150e6a1c98c91ead424e4b7996912d223449fa8971317e4b144b687272126535ca8c85292e8d4a66962996912d225bc4ba896d27ea25c4cac88d1317e430c94c8ea70bc66a6a9fad80b015e4fd2844cd5312e625d46b290893131453e04a837b229d595eb2b92fea7bb325c641972327ba57dcb875899a6526262b87d3292e1d6266c4c92feae1f5c3c97f5833a63e4bfaa33d46730653a7674e8e9b1d416556caa98329eb320a47ac537f9c0e4dfcc0552ffa5fe51ac8d058c5b18a60caac3d58712ed5f4696297d0b1f34b14c7c5357a58a4d5c4bb4ff59fea25da9e7d2c5279d6cced998976a5ff4bfc7f652c5a58a602aafecbbb32d22e04afe4f8b977665a45c08f8aa5ff4bfc7a694faa8d73d34a35524da49a25dab05d60b12ed5cae7a6972aa2f745ec4bb5a679e9a699ac7cd8f912ed5f5ebeb89769c0f3d347035b019e9a6c028a8cf4d22a16046c088976b5cb3d34d725a77b4ee25dace3d9c712ed66f6cde8976b307660c4bb5959b2b225daa8cd51912ed42c68588976a15f42bc4bb5a3b91d625da753c7b312ed4aa63d88976a16b20fc4bb50c7927a25daca1c93f12ed4d9e42789769f93354c7e44f4d92d665a4c058f4d26ce650c4ba90c7216a25b44b494a525523a9a7a6d0c726ce602c3938f4d34764b54d1d82c912de4efcaef90c726ce602c39393cb28c224547a6994312ea20fc0b6977b1f0a6544b8c88291fe64b74c20833b327e564cd5a95a32b52426a96ad36325aa20a4b6d4f8582da0b244b793bf2bbe431c9b387272796518448a8f4d328625d441f873d1f0a49dcab295a332d24a2c82a8969356a651a7c2cf85028a55fc4b45a3bb01602bcbc653cba6ce) (q (ReplayFast.packedGroup 5 0x60ac4b793f5258a0decc0580af36660e4c21f91cb192e2fe4641996917026aa4d5d8fe5262e3d84cc58ce719a257dccb48b812bae5492afbd89732465c8cafb90892c2250bc67d8cfd2fea5fdc19c911f22463f0499e849d301602bc1a5835f2c7d6cce9fa97bf12e560aec64939527ea25c4c5f980b12de65a44b4982b015e6ccc812958712de4b144b699691cc625a2ac3d5871eb661647e2852728aa4fd44b898bf305658ac16994db2f7e25cab15d96912d225bc8e18527204a58acd1195df26c625ac3ee96dca8ab5154aef9b06ab0f561cc0580af06f66742ac3db332b0e1fcca70558792de65a44b4958713ea470cd9993f512e262fcc15902523b24b144b698c919066b4c6888cd117f2472c5c08c972d82487497399e5218e25cc6a9843f342641149fa8971317e1f742b0951aa08b411484094690e6e6aa47a99abb2bae3be47f2931730e23acccb4896913ea232c46a8971317e60ac962896d3016437c5b7851b0cb6685c94186f90b2a164c75f5871b0e2625cc9191f12bee4224c8a9610a9c325bccb493f512e262fcc15902512d21fdc8405587b6664fd44b898bf305625bc812996912d251542939586b6674fd4962896d249a25c286fd96917022c04c925915b22a618486f947cb1934e54c0580af31926ccca7095df360d6cce9ca9b33072610fc962896d32d225a44b5960b1eca3ae475a8eb127ea25c4c5f90c3301602bcc6d896f32b223441bd998b2b1a12e4ce894f732d25944a3398c522da3ff2a7bd4f708620b4c1f783172e2a04ac8f1911b0a523c547a980ff0ab2624ca8d51e3b2d225a42f08eb91d6a2344962896d3016478cbf3949331b95386962896d35a64fd44b894e110f665a44b485e1317e430cc6d90c7328625bc8108971258a25b4cb489690ab23f143fd87ff325664ca810d2c512da6b4c9fa897129c240844b7995932d225a446893b5362e4abc294974925ca56243cd91b3337963269fa89710ac225bc9fa9395319265a44b492c512da25c4c5f90c3301602bc468837b1eae620c7fd4f579eae6744ca358c9a7ea25c4c5f9395305663241bd958d25916aa6cb48b8116026aa2861c8871102430a9cad3f512e262fc962896d35a634445fc9969170225a44b789751ac665649ca8fb131b6650c86390432ca217f4c0093b50d962dbc2ac94052a7e546c76e97ed35da6aecc449897261e63e485a89731aa610fcb2998fd335e4fd466899230fce4f72c7cd96917024b144b68969208617f45b7953f12ea4fd44b88fb131b6650c86398bf12de65649da85592a365fb4d769abb17f26224c4b93953002320c7f29ad30d96501476e8f5b0d7a) (ReplayFast.packedGroup 4 0x4d8cd3391511d2250b42b180e101be4b9c213841f0e4e603c4ba91ad240949364b5924d12de65a44b493b511a2470c9ca93f512e260fcb06980b2b6649041bd91c7135267449b2835f190662fc962896d35a634445fc953309720254c5a914f17763e2cafe950f1fca6aa4a92989716023a748e58cfd2b8644acac8989d0f721eec3cf9459028610347c4943b2ada109c82651cba7ea25c4b06896f2396325c98b972319a2648cd548d6519ce4b145fc996917025aeca178ec52c2264949918b6f34ee4222926d3f512e24b14926896ca76b602c9fa8971307e583492089a91d4e65a44b492c512da4aa49da93952aaa3d944b584b9012a6554a339864aaab25ac9ca93f512e260fcb0692a91d4e602cad9924106f626a4ce89365190665a44b492c512da4ed46888bf909720254aaa98b51f422eec7c595fd328e3f94d549525312e51f45e7940b2dee2f8c5f29743265e1ab4a33997d29a151f69fa8cd1324625bc8e58c97262e25c48958c832c1a339cb5d947d1aca61848498fc8b07f602cc1f982b258a4fd44b8924d12d960ae9fa8cd13056339c4b89b33225625bc8e592c517f2320ccb48b81295a3f945e78d11319235947fa95c735526b34c4b96bb2dee2eeca054ff5a7ea25c43908ff4b6676ccc9fa97beb667354c9ca8d113192))) (q (ReplayFast.packedGroup 3 0x25407b81052a6d4f3ebc692c512da49344b3996912d26b4c2c193ceaa6f4b144b695371eb1650e962896d32d225a4ca186fb26ad5e369fa978d2e3225aabc6d2c532d24934c0580af2f1a0b4ccc593f512e220a44b4896d24a2405c4ba83a7360225aa926d24d301602bcbc682d32bbe662c9fa8971105265a44b4896f1c0e5cac468873d328e405c75a896b0bc2617cd72572bb0164934057978d05a6662c4ba83a7360225aa80bd96912d2577c4b788d10e7a651c9fa8971202e25acb95937f12e6158cc074e07a49a4fd44b59719b01602bcbc682d333160dec4b888292e325cac2588e07277e4dfc83f9ae512e6) (q (ReplayFast.packedGroup 2 0x62fc962896d35a61b9ccb489690bfa494481e93d52879650e9fa89710ac249344b3978d32864fd44b892c512da660cc5f9ad332d225a44b78ea92a36172c73197d6aa37546c962896d12ce1b9ccb489690bfa49444b8903d0d3e5aa441197d89d534fd44b8924d12ce602c7548eab015e4f3c7ca896b06f6) (ReplayFast.packedGroup 1 0x602ca5293f512e24b144b6996912d225bc92689672f1a650c9548ea72482172cd4d5241b0164fd44b8978d248226a44b7837b33a24d9492689672b66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004002000006000006000000004000800088400000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004002000006000006000000004000800088400000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004002000006000006000000004000800088400000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 82, 87, 91, 107, 122, 157, 158, 181, 182, 205, 218, 234] 0x40004002000006000006000000004000800088400000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xecdd2254)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb5563234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12263d272)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x11f88e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13e84c)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11462126a)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe0dba372)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x147e88288)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1422644b889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf4de2258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129e4c276)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x154878))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10e615428)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdbdb035e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14267d284)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xde13c1780f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcd593242)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x13766727e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11a62d26e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe65c5388)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf0dda256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb956b236)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125e44274)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10c611266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f677282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18620c21803)) (.fork (leaf 0x10d19b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xff5f73ec)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x120890)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1346614c0)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a2334648c5)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x116e2626c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe3dc024e)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x14224447889) (leaf 0x149e8c516)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x11e88c)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x12de54278)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17a2d44e895)) (.fork (leaf 0x14227448821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11161b268)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x145683286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2844e81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04406)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd159b244)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x139e6c280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb155b2b4)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11e635270)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1298a2)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14fe9828c)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e27c4c897) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeedd63aa)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x11b806)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13a8c4)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4d897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10ae0e264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758730c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13365f4bc)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11562326a)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a512)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12d8aa)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12be50278)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844e899) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdcdb2362)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x143856)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x103e003fe)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xcf597242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13866927e)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11c63126e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe75c738c)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1468dc)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12c828)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbc5712e0)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13b8c6)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc32863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613424)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12581a)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14167b284)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19222424809)) (.fork (leaf 0x1422744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcb58f240)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x108177) (leaf 0x13f8ce)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de39c678c7)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11862926c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x128820)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14be9051e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x6d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfadee25c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xc3d802fe)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x12fe5827a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x10e1a1) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1358ba)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdfdb836e)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x146685286)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1328b4)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb355f2bc)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x139842)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xeadce252)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1478de)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1aa2744a815) (leaf 0x148860))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xeddd4254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xb6565234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12363f272)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x20230440841)) (.fork (leaf 0x17e2844f897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10a60d264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc6d8623e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x132e5e27c)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114e2226a)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x12789e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x148689510)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5)) (.fork (leaf 0x1b22644b889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf5de4258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c848)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1348b8)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdc5b1360)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xce595242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x137e6827e)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11b62f26e)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xe6dc638a)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14d693524)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf1ddc256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba56d236)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x126e46274)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12422)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1428d4)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1322240c809)) (.fork (leaf 0x1422744d88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10c153) (leaf 0x1005f93f0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xca58d240)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11762744c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe45c124e)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14b68f28a)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x6704e)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12e82c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc357f23c)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13d8ca)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda19431825) (leaf 0x111e1c268)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdf5b736c)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x145e84286)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xd1d9c336)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb255d2b8)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe9dcc252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x150e9a28c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb8569236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125643274)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133836)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x124898)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x10ea1b) (leaf 0x13e675282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc8589310)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x133e604be)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13683c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe35bf24e)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b514)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(conC h 6 (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x4f01e)) (.fork (leaf 0x1722844c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xc157b2f4)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12ce52278)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a268)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdd5b3364)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x144e82286)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105603262)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x122894)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x140850)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc738e3)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1388c0)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe7dc838e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x10d197) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf3de0258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdb5af24a)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x13623445883) (leaf 0x141e7c284)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2744d895) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x121812)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668cb)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13783e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe5dc4250)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14c691520)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x79072)) (.fork (leaf 0x13e2744d81b) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xc4d82302)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x130e5a27a)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16629451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x113e2026a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xe05b9370)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x144858)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0x10c159) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb4561234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12163b272)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x12a824)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x152e9e28e)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xed5d3254)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb5d64234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x820fc1e83b)) (.fork (leaf 0x14227c4d897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x109e0c416)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13e8cc)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da394568a5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x114621440)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x12781e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x148689288)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x14a864))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a64d276)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x134838)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcdd94242)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1376674cc)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6b8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11ae2e26e)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe6dc6250)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xf15db256)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb9d6c236)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x126645274)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd8daa248)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x142854)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xffdf83ee)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc9d8c240)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x134e6227c)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba354668c5)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11762726c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe3dc037e)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14585a)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x6604c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf95eb25a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc2d7e23c)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13d84a)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11161b434)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x145683504)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106605262)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd1d9c244)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb1d5c2b6)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11ee36270)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xe95cb252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15069928c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12b826)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb7d68236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1942a845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x124818)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13de744e6)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfedf625e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc7d8830e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x133e6027c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1622bc568ab)) (.fork (leaf 0x15a29451825) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x115623444)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf75e725a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xc0d7a2f2)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c651278)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110619430)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdd5b324a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x144681286)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2844e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x131832)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x122814)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1386694d0)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac738e3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x138840)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe7dc8250)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14ee9628c)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12c8a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbcd722e2)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x108a0f) (leaf 0x128649276)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14266)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12589a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xba1340e80d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215429815) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xcbd9031e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x10c177) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x118e2a26c)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1288a0)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14c69128a)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x72064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfb5ef25c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc4581300)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13065927a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x14e29451883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe05b924c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x146685508)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x123816)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x13b66f280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11a804)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1398c2)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xeb5cf252)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x15269d28e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee5d53a8)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xb6d66234)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13a844)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xba15426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d418)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13d673282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12f82e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x13365f27c)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x85)) (.fork (leaf 0x1422644a889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12d82a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c8c8)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10fe18268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdcdb224a)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xea1541a815)) (.fork (leaf 0x17a2744d81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1035ff3fc)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xced96242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x137e684ce)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11be3026e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14685c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf25dd256)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbbd702de)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13b846)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x20238440861)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd9dac248)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x140e7a284)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x15222414809)) (.fork (leaf 0x17a2844e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x130830)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcad8e240)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13f84e)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c678c7)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x117e2826c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe45c1380)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14be9028a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x6a054)) (.fork (leaf 0x13e2744d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e8ac)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc357f2fc)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x12f65727a)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c4f897)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x111e1c436)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x145e84506)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x107607262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xd259d338)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb2d5e2ba)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea5cd252)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14785e)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xf05d9256)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb8d6a236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x125643484)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1338b6)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd7da8248)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13ee76282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14620c11803)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x120810)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13466127c)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1368bc)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xe35bf37c)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x5602c)) (.fork (leaf 0x1b22844c889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf85e925a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11e80c)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12d653278)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a432)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12681c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x144e82502)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04262)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd0d9a244)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1408d0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb0d5a2b2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11de34270)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x129822)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x14f69752c)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(prev h 45 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10ea1b)) (.fork (leaf 0x13225c4a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf45e1258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x12964b276)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdbdb024a)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c4f6)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2744d895) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1025fd3f8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x121892)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x136e664ca)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63ac6d8cb)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1378be)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe65c5250)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x11f80e)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13165b27a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c629451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe0dba24c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x1448d8)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10960b414)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x20220430841) (leaf 0x13be70280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb4d62234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x121e3c272)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12a8a4)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x15369f28e)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 1 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37aa746ccbf199d38e671c8b049d1738e45814e899c722c02743ce3915fd3a1671c8afc9c3b38745124e839c3a288a740ce1d144139fe70e8a1e9cfb387450e4e179c2e285a73dce17142939e670b8a129cef385c5084e759c2e283a70dce1b13f539ce70d89f89ce3386c4fb4e6f9c3627d2736ce1b13e539ae71889ea9cd338644ca4e679c32264a732ce191321398e70c898e9cc338944b94e1f9c3e258a72fce1f12c1388671089549c2b38844a94e2b928a38ac70a89369cbb38ac4994e5b904e180272cc82b0835395e41481ec9cab20940824e5390520202728c82900fd393e41280729c9b077c2ff883a9c971f7420185789c9318543b54e478a9e22bc2a64e458626390e26f854c9c83154c26785249c7f20ec2fa877d0eb1344e6898de69c7b03544164e3b962e185c58c4e3995f237d457d4e37906206d4274857e9c6b018c02e4e339066087467a82249c2320bc29288a70a45382e4b5896d1c1b101403888369c3727bc6f989f09c2f282c2758a0c9c27289c5148e0f8a1220ba70eca191bf6286a717c9db13b221d44d74e29938602ec4e24e319c6227544e189c51c4638c47138e1913aa38a44c28995134e38c470c8e2513aa38a44eb89bb137a26bc4d189931c5e260a711c99910e6266a714c9c5138625ec435897c9c6338c47148e19132e389c4c48e2312f2387c4b48e1d1c1e384c70b8e1b1c1a382c6668ccb11f1382e70589069c1b383448a4e1b9c36247a70bce171259384e709893c9c1f383c4a64e1d9c3a256a714ce191c4e389470f8e21135626b44cc899b132a26144c3897b12fa25d44b189551c5238547088935126e24c44928d5f124538a64a2893f128203047144e319c32389c71289bf138226bc71689a7132a261c717c97312d621944b64e2d935e2664437899a9c5738ac4908def124538ae70889249c53121c4164e19931637e44c64e279c4a388c4bb4e259c4a389c70c8e151c22251c4a48941126a24dc49889251aba248a713ce2112ad389670f89649c47388c7108e1d12b1388e70f89669c43253c6fb89509c3f25746f8895e9c3b383c70c894a9c1f384c707893a9c27385c709892a9c2f386c70b891c9c37386c70e8ccb199223da70ece0b1209386e70689129c33383c70a89389c1f384c70789289c27385c709891a9c2f385c70c8cc9198e23d270cce0b1205385e70689109c2b383c70889269c1f384c70789189c27384c70a8cc7198a23ca70ace0b1201384e706890e9c23383c48b8e111c26330c66088ee9c27382c47e4e119c1a242a707ce0f1c22331466188f09c23382c47f4e0f921a383641489089c17209447d4e09801222940054e078012228c0054e05801222840054e038012227c0054e018012225c0054dff801222140054dfd800a21640034dfb800a215c0034df9800a21540034df7800a214c0034df5800221440014df38002213c0014df1800221340014def8002212c0014ded9056209c4224deb905220944214de9904e20ac4204de7904a20a441f4de58016208c0044de39042002a6f0c8050015377e401800a9bbb1ccc0054ddb8e62002a6ecc72f0015375e396800a9bab18ac0034dd38c52001a6e8c627000d373e31280069b9b188c0034dcb8c42001a6e4c61f000d371e30e80069b8b186c0034dc38c32001a6e0c5e5000536fe2f180029b7b17840014dbb8bbe000a6dcc5dd000536de2ed80029b6b17640014db38bae002a6d8c5d5001536be2e9800a9b5b13f40034dab89f6001a6d4c4f9000d369e27b80069b4b13d40034da389e6001a6d0c4f1000d367e27780069b3b13b40034d9b8982000a6ccc4bf0005365e25e80029b2b12ec0014d938862001a6c8c42f000d363e21680069b1b10ac0034d8b8852001a6c4c427000d361e21280069b0b108c0034d838842001a6c0c41f000d35fe1f780029afb0fb40014d7b87d6000a6bcc3e9000535de1f380029aeb0f940014d7387c2001a6b8c3df000d35be1ee80069adb0f6c0034d6b87b2001a6b4c3d7000d359e1ea80069acb0f4c0034d6387a2001a6b0c3cf000d357e1ce80029abb0e6c0014d5b800e0e640024d59800e0e5c0024d57800e0e540024d55800e0e4c0024d53800e0e440024d51800e0e3c0024d4f80060e2c0004d4d80060e240004d4b80060e1c0004d4980060e140004d4780060e0c0004d4580060e040004d4380120dfc0054d4186f6002269fc379001134f61bb80089a770d8c0044d3986c2002269bc35f001134d61ae80089a670a5c0044d3183f20012697c1f7000934b60fa80049a5707cc0024d2983e20012693c1cb000134960e480009a47071c0004d21838a000268fc1c3001134760e080089a3704640024d19822e001268bc1150009345608980049a2703dc0004d1181ea0002687c0f30001343604c80049a17025c0024d09812a0012683c0930009341604880049a07023c0024d01811a001267fc08b000933f602d800099f701640004cf980ae000267bc055000133d6028800499e7013c0024cf180660002677c031000133b6017800099d700b40004ce980560002673c029000133960028027000d338e0028025000d33860028023000d337e0028021000d3376002801f000d336e00080170005336600080150005335e00080130005335600080110005334e000800f00053346000800d0005) (q (ReplayFast.packedGroup 6 0x338466e8def19aa33447298eb3010e35e46e0801d0ee207bc3e88f149b4b1fec4184ef7807600e401b8f31082e032c79d8f411bee20bc7a88d891bda3d547a78f4b0a06148478e85590946128477d8f571bde33a46758eef1e363d6c41e86c30d923a9c6bc8dc10ee23aac41887f90fe2202c4244eab907a0aa47558329112a1a6c41b4dc19b823bda7adcf5b1b4a17147ac4da5882e032c7a0882f10663d2c7ab8efb1b46369426284cf09a613442818ead1076061c0a88147068620dc1fc8de90bda196c31a88389eb7105c0658f411dde3d4c7764f598ba2061a7a6cf4d09293d5e7898f4b1b753d564198dcf1ba619626ddc82f0a5a14e42904efd87ee3bf27a9c4171e8220bc4198f4f1bda36246c583fd07fe0fcc41b8f51030e17447a58efb1ea637a46da8dbb0cb53d4e76c8d9509923ab441d81510686051a7a8c5b3087211e27a7c8331b86371432c4f119e223cfc2e881869e83117c2358f411e9b22b424b4f4983c23d227a5c45d08d212527a4c5fd1075368e41785211b46147a79ecf3d105d3d1e3b688ed0ee13d16417850d098a147a777cd8d1ddd3d0e35488389e83117c23584949ddf3bbc6f64d9d9b3a20ba79fc72b07923c4a79dcf3b1e7e205479d4f3f86e220f279ecdab1b4e147279dcf31105e00e44198037007633ac6748f009e7313446f64f019e163c0472b8ef89e6333ac674882d018e3cc441e83711e6b3cd40c34eef90663bbc6e886589e6f111431884790cba36247574f35903620e2799c83d06a23b8278cc7fb1e313cc640988389e5f1fcc7598ebf1b1a37b2777cd8d1ddd3cb62aa854c9e5715542ac88489e53312c16c8c4c9e4f32441a28c929e4b20cc32d88dd0cb13c8e37088489e4332847028ca29e1300dc7068f09105a20bc01c8833007633ac6748f031e02395c77c4f1b9e363c8440a8f1a9e430dc441e4f1f82a206ea789cf13105936766ce8d9f0a393c7641685350a663c4a788c82d07923c4278dcf09105a00dc706882f007220cc01d8ceb19d220e43828ec91df216ec0c44f1989d215f278bc82d08ca11bc24a4f159e0a08ba789c48f11761242788c82d0b8a10e42474f018b6610e423b4f099e12207441c4f099e1220d4417803910663c043da80371c1a33d401d8ceb19da339c6748def1e2220bc01c8833006e383401d8ceb19d2031c41c8ec9030d3c461168f030f9620e476486390cb6141c3d58db90e9237a472b8ed3888211da784cf091e0200e44198633105e1ed401b8e0d007633ac6748def1e06196c28387cd0f5636e47698e5708ee3bec6cc8de9088220e2787cd971b2a161a784c81d10713b4e41785b31da611dc6cc843f1bd13c06780836f107a206441c4f019e0200dc706882f007220cc679803b19d6339c6748f09006e38344178039106600ec6758ce9018e20e476481869e133c0c784886909d220c2786c7190d913c2e38288389d9f3c0c784cf090b663b3a773c8330cba3b9c77d4ead9062161c467857e9caf16ec0c44dd79b1e36946f64db18a8a232c2a34ebd906611d477d8d8f1b4a3abc6f685f30cb13b3676688329e13062c71e8e4f8b763be623b88bb08e93c0678088311df23b5c01b8e0d105e00e44198cf50076338466e8ceb19da339c6748cd519a2394404180870032007403a81ef1c9e219c7848f011df20dcc41887f519ba00dc6688e0d1dae3944043801d03de20bc01c883319e633d401d8df719c233ac6768ce719d237bc66a81870192031c2e58ebd0afe15c42b78de903121aac2dd8f0308ee11d46c78db11d6a375c25b84b9071a114422787191db63b743098e569e1320f41b781870312031c2e581b10b763c0c41c847708ea1104784883d106220bc67a8df719da339c6f78ead1dba0aa41948323100209442bf8ebf1d6a363c6f68de90aa614047234ead99ea33846768ce71bde335478287fb1db618543e786c10ed61aa47564f098e323c1e76d8edd1e0b185c72b4f038e0a20e2780c37310d23be46758ce9030d3bfe6c88dec9dfb20bc4198efb098e133c6f48ded0c6a17a432d4efb905e147c465851c9df300dc01d8039106620bc7068ec910713bde6cc8de89deb20cc6c88eaf1bda373432c4ef38582222c1614ef19b221b22770cee110793bbe6e68dec9ddb1b2447286c29dd737546f64ee9906a19cc46e86709d9316cc7644ee79b4a3aba772c8c31dc53a8e75188369dc720cc2648de90c5e17bc32d4ee186720ca276fc6ad0ae211041f84edd906a3b6c446822c9db708c441a4ed98206136441d4ed780fa10644184ed583620642769c82f0b66143c7624ed1864a20f2767cec910713b363178ecb8bda196a764c705088a11da763c83108323942762c82f07661ed428f4ec3840207f46f34ec190760af41628d1905aa37aa74fc2051d3d3afe3608dc70d8d3af641887f50af93aee0cc818c9d7313942a24eb79be6131c28684c29d6b18443604eb38d92236c3634eb18cea236433c4eaf8d0219fc6f64ead9b8237a43a7874d0e7620f441d833706453aae154835106413aa638a871b10913a9e1aa880110613a863688ea09d4b1fbc30587890ed93a8e74986bb1d431b546f64e9f8406379a74ec54f1192152274dc0dd01be37aa74cc7ed0fba0ca274bc6950d3237a274ac67710693a4e41b86b71b9a1aea748c24f049a379a747c2350476) (ReplayFast.packedGroup 6 0x365441d83391efa0a6c31c83290cba196c1a98dcb1df93df66ca8d97106236643fd8efc9e1f3c3c6f44d759aee20c427487fb0afa36046ba8f7d1bd93dc677788331e4a1c9c2f48f711b0237b277ecdd70b093c3e78788309b7b20cc6de8efd106a0a5441c86350cb617a46da8f6f1bda22e47784efd90663c9477a87271df93d467648729106620bc3da8f0b1e023bbc72b8efb1ef63e047a88de9082235e47a586c89eef20e47bb88329f073d3c6f64f51907a1324776883a9f033bbc4198dbd0c6e196c2f48db51bda36043644f7b906620bc41e87b51e163c047778e0d1cae3bec7bd8f81106620bc3da8eef1ef63bec7a8849d1bda3df441985e90c6e196a7c0c1871f023bbc4198dbd1d6636046f685e90c6e196a7c0cde9098e13242658d99107637b419c8d8107fe051c759883702a609441934f7f8d7e20da7becd991bd13dee2088d791d6536662728d990f923d026bbcd771b2e37a27bcc29f1dc13dde6de86350de53ba630a87cf1dd13bf62f48efd1ee13dd641986310876197423c849d1d5d36f64198db71b7a196a7b9c6cb11721b227b8c60d1b6e1b2277aceef1dea11d27b7c5e91b6e37b420686c09edb204c41c4f6b905e154c28084c50a453b7e1f98ede9b17363c6c584749ed30b744234f678ede23643b94f65905a06c406d4f638992130a7b0c4e50ed53af641785350a761482722c3111c893ab663e8e0318fd3b8e2d985bb03113d4e41c87051ea53b2641681ab01b53bf66c18dec9dd7361c7754f098352061a767c6310de53cc66258c4d0f1e1e446f64e53905a06dc06d4f0781b620b279bc82f007220cc3da8f371e0e3cdc7ae8ce919d6394c6748ce719e63cc47278ced19ea3cdc76e8835045a1f447678037007220cc7818f09105e00ec6fb8def0b66140c7a88efb1dfa368c6c48eef1bda3b6476488391dc620f47ae833d028e055c19382511dcd3b8e41b83f90be6196c31a8de91b2a36647a04e53830e21a47294e578b66395a7afcded0be61afa773c71d1d653b2640b88389e6f3b3c6758ce9006e00ec417803910663cdc6748ceb007220cc417803700763b3c3da8ec89e6f1ed44188f5d10663c0c4178f37030e172c41c86311cae3b9c7af4e518b8e172c71e4ed7853620ea7afc83109d21fec2bf4ee79b163b9a727c82d10d20352764cf371eba061c434882d07921c940d78f129dfb20cc78183fd1dfa20e279bc8331e0620bc2d985031b463cdc41c4ecf99d200dc01c88331e623c0c4178cf3007633ac6738ecf1d92393c7838039106620bc3da8ce919ce33ac01b803b19e600e4419882f1e623b3c7818ec91c9e20c42e58f5f19d633a4764882f1cae33a46738ceb006e00ec6798039106620bc7988ecf1dae3c0c7928ec91c9e37dc6f784771df639447718ce919ce33ac01b803b19e600e4419882f1e623b3c77d8f0308ea3b5c7928ec91c9e20c42e58df71bde334441c86311dbe197433f8dd71d5a138c26e8de91dea36dc6da8f0c9dc720e431884411dc6141c3e687ab1b323af27afc82d082e0f243928f129b4b141c3d54f079eba3cc467a8ce119ba33b46738cd519a23c1a7aeced7082e20b2755cb9117493af66dc8de89dc711dc22088310b9611d47928ee309c613746f48ef51b6e36d47864ee3905e3bec23b84411dc620ec14f8ebd106e0cdc23a88330c62197433f8dd7106215fc40083289c9f21a44168e4f03113b366028e01180d394641e881310713c4664e8f109d9300dc01d8039106620bc76488389e0f3c1c7284ebd90623bec75e8ecd1bd2138c6cb85869e3f20b40d880d49a8322541944dc18b0e20c278ac29f06453cfe79e8d9d0ee1394e7988cf519da339c6708cdd19aa33447298f079e0e021c78ec31b03dd3d4e41c843b0c62239c3794f1b8d4a20e27a5cf4f07e637b27a0cf4f1eaa1dc2790cf21194d3c467908ca49e633cc43948f111e820dc441e4ef78ef61de44244f419e621ca440a8f11905e00e441987b51e213cee21d84789e233cc46758ce91e2217142e881869e233c4401d8039006e3cc420b80cb1e763d046fb882f1dee141c7a58da31ea236246f68f551e9e128c6f78ce919d63c6c7a9883d0a423c742ac85551dde3bec7ab8f3f10663c5436186c91af237043d58637101620446f4884909921fc441d8eed10613c466f78df719d233ac01b803b00723c6c7988f3b1dee3d4c41e80cb082e3c4c41785071e96148429b8f1d1e82368c7778efb106633746688e53010a006c0de8f111e9e37b41fe83ff106e3b640c3833d1a8206240a388831e3d3c463648d791b821eac31c88389eb718e432d4eed85363cca7a9c41701963d0441785071e96368c7778f531dd93bde79d8f310196105c417803b19d633a47ac8f4b1dee141c6d14ef79bee00ec01c80371e62105c0658f3b1e823d2c77b8f4f1bda362423c843b10713bde77b803b006e3cc420b80cb1e763d2c7898def1bee33a467580391e823bbc78d8f5b107a20bc66e8cd11e22394c36185070d9202147538521003614dc0de81871a820624755888303753c4677b803b006e3cc420b80cb1e763d2c77d8f571bde37dc6748ceb00723c447a08eef1e363d6c41e882f1eba105c1fe83ff106e3b640c3833d028e05446d286c29ebb37b47aa8f149eb317142e881869e2b20d479d8f310196105c67a8ced19ce))) (q (q (ReplayFast.packedGroup 6 0x113441c5005a00a387c4e289c31c46387c4e1900520263f6c4da899d1cc63f1c7058e5f1c2a3f5c72e892f10ba24c2711c9af1366388c7ed50139332028c4cd50118356064a673cbbd19ce2efa807ca570ab62962806c2a31bcd402e06b882c9c87154c7214fa39d3a3e8c2ab8deca0131b9c37488489faf3f5c4a14e1f9c3e2732793cf27192d401e7938c94a00b387c4e74e0b9c1625ba7e3cfc712fd400e32e8832a003052443c814c9fff31cc3e58c749ffb2db411e8b6e9ff72a8c2c98aa49ff32ef436b8bbe9fef2a8c2cb8aa49feb1c744164ff39bfa37aa7f8cadf1c5a2b727f7cab115662a8c5528a9711022a3a7f6cb6d0d062dba7f5c57d10613fa611088329fcf20cc112885b04413f960ed826c9f6b3abc7da8dec9fc720ec0ed834305793f8636986cf10913f7e41d81d705aa0b027eec83b03b60cdc15e4e6b8c7a0eac32d4e298a1a14446f44e2d835e06d441885cd1059386620a848e9c4f13a42a24e2584ee1b5c41b4e3187920f2c733c22f106939a641d829f05fa0af270dcdef073d385e28a85131bd13b6676c882e9c3b1a7c34e8de89c572db41228b6e9fb33f647158e1d1c2e39cc5048e1b1cd2399c7188e251c4e38644f589d913da26647168e291336276c229896c9c5325cc4c38e29133626644ed89d912f625f405c8483105938a64ca8983132626a44dd8e2913a1399e73389a31cd638bc4db4e699cd638bc73489bb13a638c44f64e2b9c2628ca7ecca35148938867098a309ce739cc7108e1f13a63f6473489bc9c4327a470f89cd138627144f389db10ee276270fcfd9137226dc7168fdb9cca267a7ecce651cce2692732ce651fb23f6c70f8e211fae38aa7edce0b12e13f667e389809faf3f5c4168941079624fa7ebc93f1e7a25027eacaeb1bfe2bb27e9cb251bfa2c9a7e8c8391666193459a4f9b90722fe438f8bf69f1b20bc7c6883b18d21efc6354f8d98d23e046354f279e4e324c7c68c909e4f20ec7938c931f363242793cf27107939866578e0719613f3e65b8e09197139a673389a91cd23f1c71389849ccf399c7e78e0b1cc13f3e7e389829f9b05b40a4806b0dfe20da7e5c15f10613f26551818315493f1e4bd8f5d12f93f164ec89db09623f0e2558dec9f8320cc1d987051e493efe6f68fbd9bf237aa7ddc5f70d7d3ee61d685269f6f137c2a54fb58be6198a7d7c6851f5d3ece3e187ad0f553ec662582db18993ebe3458dec9f5b1ec43d54fab886e0e9c1cf4fa989d63d742bd815e9f4f15247d18d731bd93e9641d875911aa1d6a7d1c5451b3e15227d0c24b048e37aa7cfc16710613e7667f8d03028d3e6e19d8f999f1a20ea7cbc32710793e5641a8e8f1bd6011476e4f938e7a1cfc6f44f918a4220ba7c7c6a110713e363ed833f1079365e41684931b2e34c624f8dec9c6720cc1128e3310760b1415e8d311a3237aa7c5c2f905fe211a7c4c6150d953e1e74d8deb007e02da7c2c2d505ae37aa7a5c0a5014e379a778c2b1055e379a77ec835045e08cc42f872910593df634786911bd934e66fe8d3b1a7207ea6cac8370d76235435e4d97905a124c6c1848e9ee31adc41b4f0f866e0a7c1964f438eae20ea6bcc6cb1dd61b0279ac15f02c634547abc16d1bd535d63da87b10f7220ec0ed821c9b7f12b425788489aef1dfc3bd87790efa37b42538f7b895221227a0cc4b0f0231326ccc8371bda0fd475086bc9eb320e445f86f29e03051c431814a9f030c143db88329e7b01341e688349eeb12cc25a88489e07158c2b0884899e733cc40e88389dc718d46f44f6d888237a2793cc9119263c9c3ef88369e6f16642ca884899d31534456854a99cf1b9436f8dec99db0d0c1364cf58f061e244244cf3905e00e4419803719e633d401d8df719d633b46738ce91bde3cdc7b68f511dc620f43da8e571df63c0c4178f750a0e368a781c8351db63b7411687d10c2e3c0c6ce8f3d09a23cfc3b6883b0e960ce47c04f0390663c0c4178e571e023d643da8efb1bda36647a084e9106220e438e8f7a9e833d5441e8f411aee20cc7a085e91b7e196a6bbc76d1bd20fe441b833d0e963e0619483550ffe20c27acc49d08f210ec41c4eef8e921d1c6f44f7590663c0c7ba88389e8f18dc32d4ef99d5e1972797c22d10693b8e6748ce71eda33b401c883319d600ec4178cf51dc63cbc41a8edb1dba08b43e886171df2137c7a387b51e793be601c8833105e1ed46768f6d19ea339c01b803b19d233cc79b8f51007220cc7818ceb105e3b8c77c8df71ddd3c2e52e8a6e9f072a8c0b78aa49e5f00dc01d8ce919ce33cc79b8f6d1ea200e44198f0319d620bc77187b510723dd42838da29e37140475c4eef9dde1fcc78d8f2f116e36047c186ca9e5f1fcc79786c50e4a185c76d4dbd8d9622dc3624f5181b220b27b6cf37105e00e4419803719e600ec6fb8ceb19ce33a46f78f6d0f6a395c7a885071b453d467a88dbd106620bc41e87b51e163c047778f590e5220c472b8efb082a3e046bb8d751eae033c79a4f579eae161c2be8d8b100237b47a786c91af237a4264883b06720a6c7a1832a9b7b3d44419882f1cae3c2c41680db1062172c419882f0f6a3bec6de8f0f1ee220d414a8f809e1f20e431c865d0cb623446f68d8b1b020fcc7874dbd9062172c419883d0f6a11dc23a8dbd107211046f48d970992) (ReplayFast.packedGroup 6 0x37a2883c60d211944168828701051220da882c7071065393672685fb1065440e41b86fb1ee139766278e5ca16f30a462050b9985230ea705cc1917da382a860cbc317ad3a165cc8bb29d032e645d64e8796e62e22862cfd116b9431e5a38b5c9fa72d1c5b14fd59faa3f4a864caa91579432e5548ac29cdb39b454950cd94fa2a4a867ca7d1531430e51d8a509c27384c52550d19476292a7cdcf9b21a230f27cdcf9b2186433c60d4f9b9f3630aa861d0c31c1643345f750c3a186432c5ec50c3a18643245e250c3a186431c5d750c3a18643145cd50c39fe2430c5c54ff19c763fc45ba4e3b9fa238ec5af4fd19fa23a1c7408e85161d3f467e88b489d0f42fc74390c115a942fe85e90bf157d42f685d90bd155542ee73690bb152939b673690b914fd39b673690b714e139b673a8e6d14bd39d67098e75149938d66f88cd71d2238d2709ce7d1c2628f2880ccd319a237bc0238ec300693c9e6f880a500c601727dfc24b0d121a341238fbe9dbf37c42038ede9cc3207c3014f8d837e041a732c1bf01113a0e7418e649f8f3a0c4e48fc71f1a278273ece831cfa39844e54ead9d5a3c9a86ccead21b1435686a90d8a1ff312462d50fd988e316a87dcc4918b143e66238c58a1ef308461b50f5984230d2879cbe31c2943c65dc8bd0a1df2eec5e750ed97722f3a875cb91174d43a65b48b7ea1cf2dac5bf50e596d62e02871ce6f16a538e65648e38a1c32b2c71c50df95422ad2739ca9f156939c65508ab69cf729dc5444fd99fb229a2732c9c91cf93a0e7418e6513413a0e4ce89b49d1b32a47464e21995232b286ed0dd14a53f6686e8fd914a939fe73f8a3ea1bb43747108e831cf639c47398a06a1bb39fc52150db9cfe2902746ccab1d193c8664f8f209e4f323c79350d9991a3c9a803cc8b200d435e64490069d5b319c75650d598ca3ab27ebcc631fad434e6308fd69cbb317c72e50d1984e3e6e8678c169c2b2fd470a4e5f97e6397a766cbf11d9a3e6c5ff4ecd9d9a3032867d0cd219e2fac7cd8bfaa19f3b3460450cd97aa432e5e090c99756431e5cb90c5970e430e5b88ff196b638ee7e88b449cdf2c547374e77962639da73ccb111cf13f4e5868e809fa33a147e88fd3161638ec58d4fd39fa62ca27e8cfd1166d38e656d8e389d172b647454e8995ae3a227eacad31d0d3a168608e851faa2b447f88ae09fab3f5457750c1957642fe55390bd952242ee53d90b994da42de52d8e6d949239d67098a389cfb277c7e34e139f1a384c73e8e75140227747364e139c2628aa7c6c9c71cc326744d84e639262398a7e7c92f1cc53a367468fcf1cc232d27e7cfcf19793a367468f8d1cc232ca7c6cfcf19753ab67568c7b1f1a31c2756cead19093f5e7eb8c791f1a31ba7ebcead1905397672e8c771f1a31b272ecead1901385670a8f9b180538567668c109cbf397c7cd8c009cbf3b346074e0b9c163e6c5fe4e0b9d9a302a737ce6f1c1638ec5914e0b9fa62cc2737cfd1167d39de73b8e6f1c762c82737cfd3165d39de7e88b3c9cf339e473b8e3b163d39de7e98b2c9cf33f4459d4e819d0239e471d8b1c9cf33f4c5954e819fa22ce271cce391d023fc45744e819faa2bda745ce8b1d023fc45734e819faa2bd2744ce891d023fc45724e819faa2bca743ce871d023fc45714e819faa2bc273fce7f1d0239c45028e789cff384c5174fc79f8e39fc73b8e6f14053f1e7098a2c9cc7398c7e38e0b1cbe385472e8fd6a16b1ca441682950e4e20d27b7cdb51edd42ce1aa8f889e6b3cd441850b19be201ec02e50af9bea18fc30785e69f6f154c7db4fb9905e155c7dc50ad9be2027403d805c9aef20bc3d884d90a493eae6f78faa9ec737cc7b14dbf8ef21dec6df8d769c0338043738734a15737cc08d810f01f13ba67748834a1531eb43e087aa9c8339044174e37835638da853c1990321429623c88b308fd428e0c4887b03194286192883c9c9f393c7a84ef39de620ea84fcdf901354276194883ca1370c8441e50998b0a20c284bc581106142562c18830a12715fc41850918a4e20ba847c26d106d42366fa85e6a117380c3e94e059c0a201a844cdfd0c59421e33888349c0f381c1ba50859bf210ca841c6bd106d420635c88369cb33d7472c507f9bea073283ec6bb106d41ee6fb83e2a0f3198c41950778cc220ca758ceb1106941d633d8834a0e719d441a5071857a20ea837cdf301f141b61358836a0d709bc41b506984e220da833c273106d41966fd84fea0c737c402e5061843a20ca82fcdef0069417610d8832a0b71bcc41c50599bfa07ea82bc2c51075415615d883aa0a70b0441d5051857e20ea827c2c310754136701831ca09737dc02950499be6130a823c161106141160b18830a08705944185041845620d281fc225106540f61118832a077087c41950398eb220ea81bc75b107540d6291882ea067147441750318a4a20ba817c51f105d40b63ae883aa057196c41950298cbe20ca813c233106940961148834a0471d5441d502181a620b280fc0d110594076191883ca037125441650199be20fc280bc49910594056247882ca027124c4164e099c120df2711c82f0a0e1ed42914fdb905e15643dd8522a00b010441983b7105d39c6738900513c638bc4ec89db13ca129441689c5139226cc7ed8999015a266a70fc9991336)) (q (ReplayFast.packedGroup 6 0x39da871d1a921c539fe7e78e7ea1bb3f3c86e4e3b9f9e46a47318e3aa18b398c7e791a9218939b67e78e631cd942ee7e78e6321753fc67318fcf23523fc45c44e139cc63f3c70950bf9f9e398c85f50bd9cc63f3c85e8abc9ceb3f3c7318e749cfb3f3c7318e7c9d073f3c7318e829cf7485473d50d59ffe4352756cfff1d5943667ff90d89faf3ffc7eb50d39ffe434a87bd18f21ed43d68c790f49cbf485c72f4e15a42e2f9470a525fa31e30727a4d18f183d39367268f49106d429e0d590a6a4bb046c08f8de6a4b720ec6f58f8503ae414292cc1112085495e21b85152259495609381291bcd494e7c18ab0a4a320b46aa83bd1b2d491e4178fb9075a155c923524f9bda44643048770a49b190c41a51b38c1e46ca925d08111a641f2924c82f2122491e4618f909f7f2db47df8b6ea3fb1bfc8fe5245906600f48935243906a0f243e79086a4832a8c0c08aa4a47f20dc036834320d948f620686c4a4770664851523993b612944ec52379db2135c0a65235824206a40c752338daa360c36352319e823152917c82f074e48b62db902ea45706ac050818ca453398c7e78e75201e3c2a913c2370472211a912c06d00de3dc2911cffd16c248865a08b4aa43f2ddc5bc8ffd1682431a90ec3391e01486e84988cd1fd5486631987aaa35717c47a14fd98e3220e290acfcf146a48547ec518f98261d2c60a4fcf93fa3b644ff4e63905e398c1da8fcea35346a441b918f235620ca90bcbe923ca2f9a90ace7f21b9452e8a588369b97111c20790189cd720cc1d58e6b1b96400a909c30d05e9484622483c322513b767578f7d1db9483e0218cf320bd4836140828b108d482e6f48e17241311241e18e1aa3c7478c3b95207888e11246f4517b905e155c283917a9d6f37a477784e71d6d453e41986fb229d48166e68dc30d95480e6e88dc50d9548063e690869ad720bc6f48e29098e35aa6aed10520b5357e6af8d5d2029458680d8d63202937266e49160a3ff12842518848a3fb100c7b851fb91663dfa8fcc82d093a102480d51f78c2a1dda8fac12123e706c40c351f1905e1ef426b8efaa3df3e0441d51ed905e0ecc3da8e291b4547ae41a87cd0792421a8f4d0031b9640aa8f3c1e920fd47968f28713051220ca8f2c711106d35b66b88d6d08e93c4e41684151e25478e6e4876aa3c306c441651df8aa613742a7517f90663abc8bf8dec9c8f154c26e8e469f6b20cc7578fb4a0f320cc7578ded0bea41e283bd07720f1477611f8deaa3b720bc2a984cf1c8222ac848518d835246328ecc5531bd9475e36091890d96361c6f651d58aaa15228e9c4150d81474662290ff22e2473e62a8c571e5230e461f4fc79546166c5524e2f86060d047034e839d0638bc7e351cd96ee472e5a58b609c9716dc72551c9a2fa3e428b9d1731069469e8d38830a38f20d43409164a38b3a846de8eb30c16102c6f651c389be1dcc6d5854ca3831b5420586c6a37f30b461f51bd8b3e37b28ddc60b1bd946e63da882ea2f345e481a519d9c4e13a48ce4dc194f22a026d4c83109ba15346d48dc0a13320c426e90991b5215328d0ce29234146de551859f154946d67bf8d8d1ee146ce2f6908ca29f39348a751b19fc21b2a74ac19f105e1ed47205073906a41cc46b8e94a35f2ec48d6cb95173946ae5838f49161146a65838e4d1611469e20686c71b2642528d2c61523471b2c6c386c0a3431314824519f89d21f24713919d9aca15328cbc58b232d3ed66f68fb50be641de4559076a3370f244165199a09237a2826c1352099465e2c88848a32b2ed45e551939ae6359c2a7519197962f7a8c7cb0722662c228c6c121030d462e0f5907ea06720bc8bc9032a31320d430386cb1ba241d28c3d1811d421b1a8c2c1ab030d460e41a8eaf1bda181c83a5181917210348ad517f8bea40a26b5d02f1ad640c28bec7ad0f6621228b2d165106945ee711917991823e428bbc7c91c4d45d66218c54a2e718543e390749c4b38946f55171a1aa434c79090d71c423c44746516f8b1e37b28b6c58f210945ae28085051bd1459e5408a96a06740cc81a819f1c1e06428b2d16511ae459a8b4c7b52005459e41a83c10f9a3a528b2c83507821f34839516387f640628b0cdd50d91457e1e48ee8a2bb361c20690b310613bfe41684150d8e3afc77f901aa2b320b43929158a2b73a846f686070d9545664168415079240528abc833075e400c89b8d71116211f28aac3b1200635cc7c85153874a386a8a8d017116e404a8a7d02b1ada41e27afc8371d463a842008f5ea29b0ebc24f847ca2973a846f685f321054526416849d0816406a8a3c83d228b0cf480e514390660ecc3de902aa2830c1c17a513f8e1a0ecc89ec4030b6e11da89dc507105d44e60cb81a303193e661a38f98a26f35c46b68478a26b12741fe847aa26739340ee8836a2631be43848ef6a25f102424e849aa25b0ea470d512b875a42927d3d08720e637147d351298756386a893d03b111240f2892cd851b1e406a891c50b1ec5448641b85f92205447e26a8deca23b1bdc3818ef6a2371ce439d8de89f6b3ed441950af8e7242ba88cc77d0efe37b2857c5f1215d4036150900ca22f074483f5115907a0cf47cb5113906e0cf4032908ea2230434837510f855a0aac6f3510d80da423a885c28d0e1e20da884c7410e86) (ReplayFast.packedGroup 6 0x4cf641d8e6905fa4cda99dc16b02954ce60a5814725d6383423b53379a32415a99ad2b108ea4bb4975818ca4df49bc75153338786389a97ec8370da24bf2998c55723b24cbe88c932d8c161dd2884cd471a96140426484e322113b26416883100f206ac764932b9a16411279ac0791e693b3e41c87191d9d4ca64098838a6430284990532789d6410a992c507105d411e418816b0216411a991c835204e217c733532183563aea98fc2e720e13df65b68f7d16dd4c76267858d0aa6419298dc835062e012c81253199c5a170c75d5273851e49ca7c0cf8110764c5e3d8882ea62b129c2568f30a1bb2b3c9758acca1ef43dc86e9199149d437686e8a64a333295c52c887f148d499e6259267189944268849198a047408c4748f42a62735bc6f64d1f828a347c0a35311882a458283fc1e520fd454e31d9152a28b20f474891449c6b49d471a4f799ef220f2987c6c111c21b0a84fcd051a1233fc84f530da57241ba8cdce2d0356466c2a44e1d8bda3874846530b9ff22f1a984c1991e960622983c5591e471b6479153058f92476428385509b631f246d85303905e154c26890309e7b0f2c79e882ca60313a43e4876aa5ff01b40a252fd8bee47ea97dcea11bda182c3654fab9a923eaa97ccd9108e9389e2e38e26a59b362496652f798a23f5a789c82d0e4a3c4a7d5ce291f554bd6551817d154939c60c48871031d437e86f8e7115462a9454d8a8f11022a32737c36f1de2426a6c4c4791b1211da73cc19903253c6e3e78f1a9e9303fc85552bfa57e20ea70ace151e9143d670a90f49d133a2473c50f7a1ba299a7a4cf4921ed46a67a48c329d9b3b345e18bdc9cef39dc8d48e6f16a94bce73b8b50a4bf39dc5a74ecd9d9a497a72fcbe11cbd4bc61da8526a5df02b421e882ca5db02b4226882ca5d716ec41752d39f264b4a8f3ccd923cd4a9e6a692a6a21b20dc1a1910ca423141490852519aa649428d9c62f236538d66688e34a4af18f492b4eb79a9e3ada946c2ab251949e61e19278a1031a247d0868d2101499e1709266a497492c41b4e2f850a38ba893d127106542be34e90ae9cb744cc72d50c3a1b6430a974ce2d0356486e90d8830a5cf192c3248de89ea320b47a8887120414a7e41681b1253d4b963da91e8a5c70c0c1808846a5c302a483152df860e0c3c96a52dd907a3bc480e52db907a0dbc80e52d997be397a96bc74b0e8a407282fc04920bd4b560cd8195108d4b4e6f48e1709c6159496451e7a21e479a968c8330f6a0ecc81552cf87660ed483052cda3d237b2965c82f074e4452964c4cd2091495e1e19256a58f1df4305876ea58b478c6f652a79a921a5430892a6a587155c2a552c18c16467c6f652bfa0a2415c76c8f81205d4af60cc8148a5773adc6f452b9854a0a9c6f34eb79a96351c2b28eb6a56f02a40558de6a28717e48a150f3a1e643d2681cb4316954aae9558ff9106d402e416900b10be3c1a67fccff1a06052295acbc72567497c5ed8ecc9a1b295c09b8a589e3f20b40258f1e9a13342468681489a0b341468581489e6b338c66e883103563cd2958c47b114e11f28ecc55723b141b688286ff0e0a20dc83681db10654abe2b6856b1bd14ab635886b31e854aae5de8279177d4aa64ed89d901ce48e4416529d9a0a4a728c8cbb52322397a953cf930be24232952cd671bd94a8e41a8fed10654a865b6889316dd382e1208243108d43068608e0a9dc718ec771529f8096408294ecd0b028d47ce92e80ad23e5425e418840d0b3e425684a88c7212d4a6e41681ab201539263e38e48a51f11041fb8567251d4a6641783b30b7640ba683c1451a0e052a94bca97155948b641783b324594a5662a90d2a3fb47f441b4f5782d63d5a949c55309ba153278ccf1910614a4635186a71bd14a3e353841320313fde5518aa51fee1684424528d849a07440fe91e6a50b04a46688205007a4a12945c03d20c13fbe5598fef151a2a5a8c9d00323d2464c6f65289831e21b40c34f4d9e9a20b2943c0ab20bd4a166f38f4b20bd4a0e1e392818a0a49fe1d38e1aa4fb3f1c8db8deca4f71c141d98478a4f314147d54f69989631347d88f68a07720cc7f48887207549de85a8f2e9fcb441438286ff10663f9441b5275813a027c6f3526785be37ac3c79266a4e70a0c42352719e9230c2834c88720d149be1ff8deca20701b47069102a4db3d743604e4d8e321b02899d1331c9a20ca935c77511921dba934c0ff0289499e6fb8dec9c6720cc41d81db1c654996308908c9dd31c6477450479062410c4349046a4c7012c416526181fe41c27c4c7191f113e6e79780451059340671e8d01203d3f3e5ab883516ee2de47f68b43218d47562e091d4a2830bdc8a04d31893a34c268bc1451a2e0522809c3c92025398e41782fd1076135c3df902ea22b20bc26b87b1205d3c5641e83371e293f8e41d82fd1fc545c641e9171056244528b8c83d067a427288ace91222948c6143828d10723d643188832a3a320cc82e889120793ffe19e908ea10337ec6f6516da2da37b28fdc83723f6420287fd0ff1ffe474287fc83b1ffe311487f923122e1463e7ff9170a42f485c8c78e6323523f3c7cd50f3a42e43ca705d18f242e382a72ecfff1cb93b3690b8ecca1b73f3c86d4fd5a3523f527e8cfcf2352398c7e88b629cf346a473c4e77a352)))) (q (q (q (ReplayFast.packedGroup 6 0x41c482b86931d4e3b64164850709d2416c40487970f4238443b9878d26894c8611b92d4a7bb4cf49ee93f70dfe0ba417182ed05de0bac3e49321061a4fb441a5321905e141c3d8930328261cdc990533da7ee1ea43cc86430c7220d4a09933d0f521e64321883528260bbc17582e905da0b8c90987a327ba4fdc41787c926064c8299ec83b05de0bac17482ed05c6484c41987a9107a0ce48389057267a1feca07532189d21bfc34987fb1d424e049a091190e3a0ffc4168d9526de451c23b825d259d4fde17782eb27ba4fdc9758e7127d620b29fbc82f106220f417582e90d264fdc3d3932110761bfc17182ed1dc20ce479990711db204047538ec510663ee4404880f0f2e1e847088efb0aaa154c1da93a71fd237b49f693faa7ef4f7499093f6a81f3b64a075413905e155c1d68f90a7ef190c41a82ef05d60ba417682e3242618e441987990f5220ec41e882f1dc20ce48389057267a3b647538e110aae503c9758e7127ed4c869ee82eb05de4c849758e7128254c864178831107a0bac17486930f4e1ec498192470dfe4c841a8909d1f320cf4a005321905e20c49ee883d05d60ba434987a7248e1ec49818ea10dfe0b8c17682ef0f921cdc9f5882d230a4c840559403107a20bca089171259e3a9c7c88d892661500ea018d951f320ffc84e8ded22323a9c9965413a7d620b2a08c25d04ce4072a07c833105e0b8c17687a30f3240bc81883b50aa63fa4750823d1d1e37e46f68dc30c1650363c79088a817111421d916da30a20b28c0c72120b535a66b4847aa39b2d6441a883316863ff48e65361a6c24604750916ca593144c27192c8a81318549ec54079d4250161ff8d94a20f17c4883521f96b220d45a68b61243d4ec641d85f72761500e9ef9401a5fa49ba7b8c5f11ee14ffe55193c115494ff66989251077a405e45b9016a7f720d46fc8e8ea7b71fec7244f6789c23d9a9e2d3c527b611ea9fcd0c51d0d4fde9f5882ca25b18e428a912c9ac7358c23a53f58f0e1e3442453f388860ea423b53f1973e2ec29f7c6891bd94fb641c86930e32416a86bd0d71e214fae46f93e98dfe1a4c9145217907a0cbc1a5909ca1bb3e643f59070a45310ec87fc71d20b54f269e490fe9c3f29ac70f9228a31f4f248c753c794d6387c9e390dd242d3a1e9e38e869fa329ac70f90dd1fa143ae9e390ea9d574f1c75550c59c3e29ac8624e6d9c3e29ac73650bb9c3e29ac85d4e139c3e384a85fce1f14d642fa85ece1f14d642f273ace1f1ce93a0e70f8e829e1729ac7854e7b94d639ea90aca6b242a29dc5454f21a7923c82788d3c91e214f9e9e38b8ca7cb29ac53a53e394d629ca9f0d3c7171d4f7e26f877f270145be2c6916ea7bb206c41c53dba3ca41829ecc7fb26014f5e39291ea9fe3206c41c4e3b94d64f1c70f8e3b1d0e4f2c7f853d59f062a329e9c179108d432e8658e88a7a303fc9b253cf8f624e12809c82d0e42404a9e6c3b11bd93dfe2fc8f7ea7972d5c9508b58a79332643fe8c9aa78f2e0c41c86a917093fbe54e8feea78b11ec454847ea787164c0b98830a78306040be8deaa77f20dc34986ff20f9494e4188a8f1536494a9c5c83d2716426a9ded05710f2414a9ddcc5117624dee61f8bc726f54ee6295853323c54ede9388c42a76b18fc3228de8a5170a1c94553b38f6a36929d8c83b0efa40b29d7c1ab256e06329d6c83b03b639a29d5c507270935fe3058d7ea75343247ea53a79b8e182c93586cb0e2a33d29d1c83b03b64e8a9d2c3b5105d4e8e19b9056a743076c81f528388861914941539f9d0243029cecdc51ba649aa9cdc60b27294e6655181711549371e6e38dd524d54e5e305926b1baa36f29c7c643271d4e5636288e30d8542366f4929121194e4e41a831103fe40926e7ce1f105a270c91c8e749cfb39f470fc9991336387c056882c9b87370c6e7926aa7230f24392867ca71f1c8433e4d7da4be2d926bfcd7f1afa1b129c6c6370c7a37a29c5c8991f2d4e267478177244d4e1e08081469cfb39f4741923913893dfe41b86fb1efd484631d9210a70b237c3d553838f921cdc3d550ab9c5a16a40c3510fa21e42aa9c0c77111b61dca7efc83b03ae3f7c43c9056a25b0f1c221912ca6ff2db47d08b6ea6fb3a245568ac0a1032db48408b6ea6f74acc616537989d21dda744d0dd1d113f5686e8fd49d17437474550e1a1ba438271cd0dd1c7138ee86e8e3aa18b43748624ff1a1ba3fc29bbc83b066e0a6c82b500da01a0bf417a53758c8620e29b9c1a9030d4dc67538e48a6df0664738536d86de42629b5c3b3105d3d4e41c87211ea54da638683b308ed4b2639f92c8a6cf20ec08082d7209d37065588fef1ff637029b2c34302894b0e1e092c2a6c71fec209930ea13348d4436918c9b5320c46d488b921314d8630386d11ee54d7e5b6868d16dd4d7622e845b249145668ac85c710594d6e19a8e06a6b319141e39086a6af1dac474876c9eb320e437d86311eb14d4e38e9352a4cf312c626879124cd38ae5b68b6f1c5647729aad34520694d4e41c92071bd218ec82d5351a12222ac818534f9db241c29a6cd551ab2452a9a5c8390df63b3a9a4d1c122b54d1e1e085570a9149be9378836a68b15542ac8ea8a68737f46f64d15a3b2135c7085045906206ac8228d151f954d0675092fb081a3aca99fc0a11059) (ReplayFast.packedGroup 6 0x4d0c9e04fd19fa25162a72ce7d29c953ae5bd93e0a9cf4ea47fd93d49cdb4f5473694e6a9d33fb45a154e79ff64ea2a72d0c328b5538e7158df91ef9538619c901ca9bf105436354dd906a2d647fe94629cef0ffc73b54db85b24ddaa6cc6c711ae1b12a6bc8390dfe502c9f654d5a5da02848ac518fa31e276a8afc8350e4a457a921c8350c2a1c94921524b8802492a9fecd5327f9397e5e38e5e9f8f3f1c7e254d3a5e62d92839cd911e9951cea398f7ca30720d47579183078241caa41c3ff29053dd64ed8f7513b1460621d9180a9a33e643eb901c9d1b13a48f14f219e423a32a5bc4e9296d533e26f876ca0234adc80854cd880242162069084a997226c80e51078e7a441aa64ce8321a1531e205849aa98b2dec9f254c397523a02a60c77f1af152fe3f59400a97b4fac4e254bb867a01b40a454b9a7523f4aa13c349284d3c4e41683c90b8e3c4a7accf59107152ce5a094b29eb31c647ac54b78ff618549ab504b808a412aa5acbb7179552ce7e9945927ce3fb45ac90c6a7ab29e485d93a927aa42f29e9c8b521054e269c48175244d49be6ab8d5124dd3f265518aa51f924f4a9bdd37b18a143ae1de85489cef37b47509084a61b335c986510f99ae443a71accd719b238d270ec6351a9e3872884cd4f0ade44227a4c29d1e914a1666a8cd3250943868708e769c7338e473b50e3a1c2438a710ce3921c53c867908e20a7c34f8487554b1a7c22e8a9f2d3e1174143de87b93e49d172b1c74553e394c64f8a850d0a11079525ea4b883c9cdf39bc41e520ba5ce482aa19d433105d441e34a9106a45348a441c5429a85220f2a05d2ed28154a2e9458832a69b356c9a6537186a24dc2931c719106a42d438e92631e5d4d669ac88349f5735147d551e799aa479a8cdc1a92335372e34f8dcaa593159496453e9a7d220e2978ced925e1448e2b5873b09ce448a72aced91ca93f566a58d471ddd428619e8e91214143268648fd4a95f4acc7428bc6a90f3bbca4354ada572525a829d053107552ae418856d0826170c78c51c38ff6470a9fad3f518993a1e8638e87173d52a619c901ca94f2f2c5d48bb4a94b206c41c50b180ca42c28b1c41322c550f603b943ca9474e043ba87fd1f5142f685e8fd4a8a3514462554a18f0e3132821c13d20854fbe9f79478a1972ab48654f7b989631343c68c4d1e624c543c38f7aa93f2ea45d854799d424464a3c8deca7fb20b46aa93fca93b37f47ab549b90721beca4cc71d28f5525e19b8e912039525688c8774a9270ce495c901ca2e71c648b9501b905a10543fd91f92036458488c93810eea13843058d30a92311042218de89b2f20d47478deb03c63b6aa10c40d0d99470e8e19420a02f20b469890171b2d523e7e793f0a91b3134798875f2479522e39b883b066e3a4496b54899b561db2a43d38d284637a2a42d2b92039520e36a90829e173c2c867541d9aae5072864ce6d1f064322a40c8390e3a481ca3d53d7906a190c9eb547f80c24ae2953c649254d51eea3d8838a8fb1fec3088747260151ee46f905aa8f3182c2fb9088a7af20d430a93d6a8ef20c43fd84150b8e13a490d53eba7d620e29f3cb7927cd47ae41a872123d551d64ed80ed13b1463e4ec80ef231d51ce6fd8e2aa8cf519c7ea4fbd9896313479882e105be3ef29c1c7af270551c67e290c4a8df49446f6511fa23e3e92a36c1b7203d51ae16f9056a8d346a46215467a89a4322a32c44120ab110c7775053a0a6226482a4fcf968620cc41a8b591ffa50929afcb6d16de4d7c9f74d699ad211da950d3e725423f3aa31cb6128b151866fd8deaa8bf2b14745545d86e239c2a2dca6127c5372e1fd8dcaa8b32ddc9f3545780ce3a3aa2ad0d11e15514e32688389b97159c6e550a78142429a82cc23520b15146a1c8c4ca89f3c2c541544d9e164332a25cb4d16c151265d8944796ee4f9c5ce521fa43e4f9a8ced19d2589511688c8770a8874ffc6fe927ca8832ec495a4e8995823a22a1fcf0b15062a5aa1ec05f20c550ee7ab814ea31f03c442351cda39a4f9a85fd0bf1fa94b168e192c4a2eb43e49389175231d50e616f82e11bd550de41a8ea1230637b475788d70be64222a1acc4b0f023132a19c55309a240d2a18c1a1051e4d6aa17c0a1033240428a9c3b922a5498641d833924c150b63f487e5109143168628e3b1d0e50ae7fe8b40a8530d2ca13c331213950968638e86a84717b493254218ff64b04980541f8aca159c6f4541d9aa23a842058ee6a4971b5492553c395464f0c552541b918e15229fdc60b27f5397685a9340a67b4cf472e84451071397672e86931071397617782eb267a4bbc0c38e2d105e39748fa85070f92461441892930ff646749a086ef1071401e3c693bc9cbb4cf4416843b107147264178f2b23913c467888e5d200d506607f906ea82f360c71b53b9a7724762a0ac3f91c514cb62719048a66320bc1d987b51b454c0e41785070f624c0a99ed33d102620e29ded3bd10754d263929348a807390c6f683bd1f454fee3c7876c9b7b182c6de533da67a20e27f4c82f0aa6133c848540f834a06540c7523d8daa48f2753c4df0f224e029eec82f0efe13449c08d9f1c214cf6417933d05de16cc17592eb1ce24fac41653f78b7a17248be533da67a4fdc37f883d105e0ba417182eb0f924f7441d8339213a)) (q (ReplayFast.packedGroup 6 0x57561598c4aaba7533c26f955320ad3b2e3868ecaaba31ef426b922cab9f45546f655cd9db23842ae5c2fd2425572608082c6ab8f0bf418882f4a78b56149e255c585fa4cf417a55c3876640baae0c7fd0fea4272adfc6970d3652a2adec4e11dfd386e3258e1aa8d720ec0ec946aa65b45ac99655bb99c6339441a81ff1d1e079c1869322ab733b6477d55b78ffa1fcc9c555b59bda47646b3854a9e4b3c9441951f1905e0ecc8f855b38aae0ee42a54e9d877a155c74e53cd905e4f348bc54cf8f22533aad8c8390df65202a66d16f1d4253346f654238e8e508aad7ce2d0362467a774cf3d008e3ba2ad6c7fd213956ae20686d50d99417e053803d20bd552620a87fb2a9156a67148eef2709569e17e87c91b49569641e834f107a0db484e55a38a0e1f249c288389c0f06747034da59f02369441755a19bd218348465179905e141c8ec9178ab3f339c6fb8e24ab3b38b42e1818aaaa33a8430386932aa1566e3fe87f51a8156669488fc6ab2f37b48b7859b297556560369558aa4f20f419b829b2a4d564e3e48e42ab234974784558f87460eec70d54c3a9862f226afc4151abd429ea95887d214d441e3209106a99720f4a658f96ab1b3f84aaa9068ab17141c8355589a62a4fd2ac3c7fd1ef14c4e8528d89262556169d2847ea8ab39f4a2a4e1f9c3e20baac1c83b26ce22247ab54a9a95220f26c3cd931b0e424aac0cf83236e20c273bcd591aa2355c73b557f905a10ec38e8f4c9dd33ba441a557da1ee28d473f557b906e1b5c13d557990621ffc1ab5577906e1a6c1294f039e0620baa85d50b105d5406a80882ea7a74f4c41b51a19a96468282fccd520bd45568aa882ea9eb53d441c5493a92620f2ab2c5b32ac9557e6a7955eaaeb0a7c3a587c927653fa67f4882ea7571f349d54fc78e723f1aa4cd49910713d5e7ab883aaa2f07fca8b5503aa0620f2986ccd32619458e34c9162a303460441c5427a84e20f2a41d483106d492e9258836a4df356493754238d2a508a7bfcf7f106d350641e8d412135425684a8830a15b093c856550faa1e20daa90d0b52a414d0e2cf9342a21f334c8874e1d9a923872712ce25177953cea79882e9a2744446f34d279a4e33c46895573a23237b4305926aa96752cc4195561aac220da8e9c7fb23a555c66fd8ce6aadf1344708556d8fc21f9c424556b906a3b6c4309026aad31ec479c5567a5d616cc0c65565a5d648d2aafc82f1c521ed4aaf508fa266423a712cbbf25563892997cd591aaa1f24997510d906e076c88655639a123e1aab0c1d1211d445641785b72229557e263922ca343136c8d05543906a0c5c02595432635557641785b30a06491a9f7d3ef106942b603190aca74320cc17e93a0a3df1efc8f7555b823603fc8885455948e20bc51a900f28a94bfe0cc833d25fd556619e8d169b5736ac6d38e10aaaf0dc4409901c9ec31d243e48f60aa271b1ca8986c4aaab1b6c3718848a0d71cdc8354fe98b6e3fa29a9cd491a8a351c9a988389f8f17bc9324e6d9cda3f1c9d453918f9e4e42aa9c7cf26ad41fe0e7907e9d8320ec6f581d71d81554638c8f72aa9f20ec0e98e68a4db49b4783554d97924acaaa5cd8923b1552638e8eb4aa8f20d482395459bd63a3c0f39322aa4f549c41e5543911e4102aa0c8330bf23d6e41987af1eb554fe0358d0904e941ae3e49384a0bf497482f5069906e41a48354dc19502494c54e8dc09f9713ac2748fcaa96f1f3ca5b553d88061bfc23d553b906a1c643218615210d4f3e70793cea93310eca4c553983b609d2a9bc83d06720a6c80e4f599eb220e285eca8f21794fd69fa8c4aaa6b1c9420586cca8db20b403d946caa4b0ffca92506399a23a440329062a9bf1c74a6f5533a01e20baa98c1411ce154be41c8705088a1aa4767552d907a0dbc8a3552b833248aaa17d255285d54a68ee81e72081549e1a88ed0aa4b1c341d984749eaf040416b9050a6d30fe49b454eda9da3d5a9f8ce3b27e1548e1d98f90a3bb09148ee548781fe379a74bce97290d4cde99b90709eb31a4c7ac4d299e5e34a481255218c2e19ac81254578202515aa8fc83b0f621cdc9c4551d9d5643b2a8dc3f9256154661688c38aa2f0be411c8fe6a8630d94a185507846a08eca834effa2c23bfaa8ac40b0d854e2641d84d10efe3e92a10c7fb1d425084a3c5507aa0e4e227fac04b1fe9544e30b8efcaa23206c41c5155a2aa20caa87c6930fc21b4c7bf550d8aae40d2a85c83326d20ecc93d83ff1b463e448f493129e071b4c781514390661c348a18832a47b1fec91e4dbd9d4236f46f64f399076446481b93b11e71427e9178de89eaf3d5c84f8dea9e4b1c341d98f249e071b3c75083b11e0554269599449178d4c3607e810926194f4e7af8ea127a553be09294eea0ef41dc419550782fe05ec6f555059de20bd2a81c2a9284d54061d690a51ade4922781cf031f2153fe20a8ea10c161fec366509f80ce427a6d6cda11b5a424aa7ec4110d81405679e804b202953ee30b86151ccd53e6134826120394966418835124b153de0808deaa9eb1bec771905aa52f2a0494b8e88a8630bfca1854f3a186403ca2d4e7986de028473c54f1907604047808d1b209d53b60b594eca943528462554ef823a379aa76c1011e0139e609081b11cf13f567ea9370a7832ab474553438b36) (ReplayFast.packedGroup 6 0x39f673e945b27c646648684e879d0e2ec284dd38b213620ec3a58facad273e643ec8f96ad23141cb24568f8e32475ab46c7fd06a21dd28e0d1c128055a2e1a5834f244d5a26785937d1d125a1e7c19672ad0b20b44e192391c255a0e51a8e82a053012c2a2501585a240927f5c5ab0b5a3faa7facff5202937366e68dd12051402680491d8ad03544c929567f907a0dbcaf0567d9c0a1b8436e8decacf7489c9915679a16a4102863c351218d47c62db91f0acef4344a2656758d4e3932832d63b20c959ce546944cace320cc1d98705200559be3e786150cf9413e827888920a159b64188a8f1f062a5c9e052018c864802741ce8328b64f8c8cc94c8ac5753cc52793e32c5a28dca6454e5905e28d480794e49cf739ecb15565ba19e544c86f92532cb54f965be93e4a9632df4a5853e196fa4f82872cb7b29614bce97990e4acd74bcc5b3525fa4be4392b34d25f16cd3a2e5578e8a9d132abc744557daafa2a12b33d57d150d4856abe9214a1ef43dc5425513a1ee2a1a867d0f72429387e70f90cea19b387c86650c39c3e2a0a73ece7d2185436e73e90da9d073a0c86156619aae5982b05d60b1bd144be21d912ea65b507c9965629ac5220f2ad0d3b52b415366a6c9512ac9b0474b2655f3abe620e28d0c80910715826b0488389abf1a8c6af50e7a1ce20f2765cecb106555466ad9550ab5b1fccad6505f8402417a6d2c2fd1b49353e6a791a09e8f3d1c4194ed19da220f2a7ec71d29f9508e31b9422aabf352caaf5517aa2e20ca986c11b2619458e2b39162accb0ec432b865527a53f1e31a86a31f8d598e74c8f5eacc347642678528acbf204c41c562ba1be58aab2ec5771df5596ea2f8e38ac5758ac71c4fab8c8e3eaaa79ce8321b53eae1e28faaacb3596441c560590622a3c7c19604acb3206cb2c54e783ae3f9ab2cca351cfe43dc55c8e212cb2539ca7988391d06270c40e952aacb3485454390de9b033a6c05b5305877a4c12a73ca8d1062485473990df1ff629e454250bba176539a989c70d26254d469a8882e9d5f20cc80186811d5e3bd43628d831b0211d2962c7cf2585418e66b9062a6d74dac95f4d639ac2358a75cceb909ca15346b292c4ac47588c41a4d0f9a1e41c28ebcd6723ad4d1e3e793471c8637b285ed5611bcd49b671e90b524d9576e0dc82932bb549861539260a9cf539c85e56579a364142945c83303b64a2ab2ac82d009651b27f9d2a928ea3fcc7e256539a363c02985ce852615594641e8e91228d593e92a9288ac9b03ec08482b120dd421e802902eac6b58d441e54c3972a3a14a614d679ace421ab03d607106145a61d98d88a54353749509458a71b20cc9c69168ac974bb42228186a65b37a4263932ca18f0cf41b782a9065950be1b7942ea7cf51649f393cb218d382614983151c1158beb178836a36f46dc9209266a21b20dc143910c9c3320b438e8e18abe71c54af956498e6e3eb2b23c83d081a3c8c9ca87fd0fe23aa47b986a90d263e5c19e8836a2ff20cc3de917e99db20dc0328cecac8b3b6482855c783fe0484ae35643a68e231c9615641a5d616c40c650b1815242c2b1fc7fd0fe63502b1ec3731e4142064ed89d9255212ac840563b8b3605bc4185639905e1ec4708563790661c34972563585525782b19cb59106a4394874942b24bd58c60eb8deaac5f0a1cab051eba16a4092904c5150c964822926d24d23d558b6523900f2c2d58ae6e0945e9e8f1ebc2f78f46aa97552c7c85373a4ba4dcaa9ac6d52a6958a634986a9106e0cf4768cf97113a3b42786cf5d1e195156a2a90ccac4f1bfc989562584ca098c0a2508d8c224232ab8d5711c494d6641a86150f9e4d62aaad5551779393630a8e4ca22720dc1279112a1cf0ce414d909ca1cb439487393cb16c9479e8f3918b0e6e4f629c8c6152721588e02583112049434673e90d09f4f5874841512f906a0f242e387210c8644bc7d35621882a1c9424d561f903620e2b0ed13321b9586e41a8633230558669489074a8c34aa4a3a94611f89585e527945aa05b40b441d551b8dfe1104a8d56158e960aa493556138b823cb26c7c833040a4a2a6c2cd851b1e3d3279dcd311e7558460d181ad108d408e811883aac1f06640c6560d8ede23ac3b652e590660ecc97252cd906618e441788330f6a4b326afc7190c1a1b02ae5c1ff2b95482e6a4882d0b8e482c38e8d5eac1718142f5908cac131bfc9f656078b8e105490d560595362ac2a91c7b52a45580ea3a9442a2bb457436356018b82173c42455ff84f2537a98ec4dd2639518e41a8b571fda518aafec719230d386641685c71c3157ee38e85c7082a34c41de849aabf320e4976869326954b36419870507664cc48aa92ccabef1cdc3e48772a17f29e47c190beabeb44643bb53798f924de2af9c6f928f557b634995ed106d57c6807882eabdf206c41c55ed8d4a1aa48a34f359e6a20c2af5c81b107141d641c87051d9d570eae1882e9acf359c83a55e9882a1c7475f55e78e3a474aaf2cded22de10342c455e3903620e2a7ec6a729f9578641e83511a81577e88c9380ab3337a47719598a53f150c2a093809a0b33fc682929eabbb02ac74855db8632382281cce6504a9558641b806d067a5582816d02d118a40e2aecc4d70a5145468a8882caaab55545df55d78f924f7a99dc1012675))) (q (q (ReplayFast.packedGroup 6 0x406477b902caac320dc41c882f09ae1ec488e8833050e5c8c1b89729014a02844188eb725da558494a97131062105441c871d24ba4a2471695bd245e4a42b93c83710720cdc95c9556a23b20dc1b897232e5202940538839223a5c9c41c8fc7105e135c3da88312e46028497697132e561444714941f1ab95cae41787b5105e135c916511d90760cdc95c9556ae535c4c4188415252a0294050883925da1c74b55824d2b7a4974b944d5d8e6e20c420a88df101e1c74353901928f63574ade902d0b7e4472b93d7131062105494a9723014a029c050883710724bb41b8871d2e4e046c92e8e912e415c9eb9396ab2b7a5ca67169288ae4f029c05292b9106e0cdcaab8838ae470dc4b915725ae0e4ad45de92ab24155c8e94a819921455c8619b82a52aad56f641887fb2b7a486aa93c6a50d52549a8d5c83b0e7a46aab86cfd72e195c7ea99944ca6f750d4ab8937aa5ef30b462a8c3f25ee5c32b8ec43b20e95c3686c970c9a9f353c6f6571b86e2204caf056919e125644b48811f049a521441d571982364a22ad1c7672b454efe7cc93beae2f0cdc74894caae2b185438c95aaa2eb1d9c3af8c39189a45d2743d3a91d0e4ad2b1ecbb1296a58f27f6d0e51fda4f2a681d4eb2d4a3fb67f68d02ac7b4b6495a9706ae13315462890d92e1258f2b89c839103a4a5441681b101423aea84fd28f213d5c463da9178ae0f3094b835539866e54e2b87c83b066e38ca94ac81b1071474e30a91d2aa9b30948788e8121e65534b83520b984a20ec5d88e7325b2482c9db8c2d21fa4ad486a8bbf1e421b9486b926725295c0e86a9702ae1b435c790570b946a3a0ab84cfd721ad5c1e616920a9ac343b48ca90f31ac15c1686a8c552e073c8486990d6a417309441d920b239e434c86b8f211d5a5c0687e92711e5230e287dcc2d24153c465ab883521d253a492f4ecd978e3b329e3d3c71e2142e685c8c52a35346a487d56ffa3523112938d27121f5482e9388c449ce72edc5e650f1976a43c2867d0cf1ce5437e86790dea42b485486f50d5990e435286ccc8721b1435e64390d6a033383480c502d9f4a40b2a22c74b288942368468de8acc3356cb3056d78c7e5b5a7ffcfff106d48069008834ac531a94b144d479a8a351c90555cb8532572ab7bc3692ded483e104920ea4c3498441d504fa09e20ea70fd0c31c3d55466aa9550a0bf334482f56c5ad8a5b9a861ce7d2185548ea91882eadfb50b4b3e50858f8e4862a1dc33928754d3e9a78f909e473c8c84256fb9d5643bab7ccfaf1e555afe673855d2d7d518e4198b4128c554eea9d8834adaf1c64306867ca06f44ccad0502da05a40da959d6df2ae142f641b82871d2242f2a7ed63f29f94c561df849f2c413efe5ab8835138a3efc95155db869e576aac4d58909524c529e4cc25190e20f45cf8bb717964b6493893c9185a4accb6b8bc69b1f20cc0ed8d8eadef0bec1a0828b1c0d5bd6222850f25995bce31c86431066571c41a56f197a64302b4ed69d2751518e5a59462a73f2e549cf511fadde51629d8c83b0fd64ec488c911eaddf42048644fbfa84a5b8c9cc8fbeaddb1f2474653cba1ca4f2ca5856eb93b612c44ec56e9a1a25aca9e4c37127914d9e41d833926ce3b02b73cb57106a534cb6c52a1969a2d8495056e58672560a9b3c83b06724d9ab71caa52c762a8ab70cce519c638aab6fcd511aa63df2b6ecd591ab63df2b6dccdd19be38aab6cd4c529d25b0ab6bcba917615b565a094b31fa652c26b0d2d922eb321c8ba5173a2e620d26b2cd651ac24922b66d6cd152d59d63fd84132ce94d3e8488f81269d5b4e88c9378ac33586441c56d1a7ce2e72a44c7bb1f21367e6cf9488ad9f206c41c56b3951e5acc4184fa99d6642cc7d44da18c2a1f1c3ba8da11c915b3651a90c2ab8b0a7cae2556990761cdcab45693ad2640dab65d44f2cd95b265ca94c4a11f5164a58502da05a3e648475485907a0cdca4256c78ea6308ab5fd6bf19cd5b16a6993e4ad872d2cb5d56c190622d0c6be969b2d622d2ab59d44f2d653c2ea278f0aad7f157caaa5495a34652527c6cf8d06b55af63f19036ad7759acb4d53e3905e135c9f15067906e076c19b9066ad7357bc55c4f07905a01e406e8f06ad6f02c405a90009f0b20ec7c2945aa88b0a7c154944510753c367508f0ca8cf20c45478f8328cd53b619c94eca62b4c5479884af27e93b3eb558ecea7cb531491193e49fa33f445ce52979f064a5ab5ac7c50a995ace54b96b19f064df2985d30b256545ee1d8917aa65720b44188079265548c638c9230ad5f0d341a48846ad5b4a84a594fff80da3ffab55c6a9107154ee3e3953aab9f20bcb1b95ceacd32d2cb3456a9905e1ed4a0950299e7a40a2995d32b20155a9eab38e2d1c8d4a8e868944d27522d5c41a9425210238ea8e9c72523a53be641991691df1530e5a68fd2ad1f5a3c41a530ba616530a9bfd10520b54d7e0c8887d03193df67be935f10663ff441a4e2b9c564dfc95156a5a9d64f2c9f056a39cfa58b451b56a1819a4092b4fd00f299251329c3c16b270d58ae523962aad3b54cca26569ba98a4f949e5d3cb16c15a6686693a8a9cf20cc11a94e6ad2f20cc7718ecb1bd1483e094920ead2b1c149144fad86de0a7c17a51999db2135c41d833727594f8e41787bd2b85516e41d82992779) (ReplayFast.packedGroup 6 0x1e5c3d08441230e154c7088ed9098a40dc7344fd9a81259d47774d9ba2da309441d89af2a6a2ae46bd883d106a20c44178a35201e20e45e987190d26366c7ec829f1ef22e4c5d48f330ffa42cc36a87cf2dce18c48c187a11b41366e5ab89af21b629e487b96a31b8254d455c945f15022a3c54b88311f064df4a698e7b1e2220d4681916d1ff2291c6bd883b146a4344417900f28ce4a847f690ef184a2f4c8798c5d27d627145d4919525b25c1c95a8bb1173a2e7c5c992a31dc22d0aab0cda12d1d5016acd94049f7f29e44d796a315022a5c86d90f71b82515474554cf90721114b0455f1a98a3582b73cb4318723fe486d8a7921ee5a8c6e090df150259b48708f111d5643b48798a8f152e20c47c18a4721a2513486596e7232a4b649db90fd106a1854af89467173a2ec495a8c2d239e30fcb868c512172312c86094cf1f7e3a02a9ac81b107148663e68eef23724862b43d3c12d0e3a2ab3bc82f146a403cb3b52c5989a3cc43b092c4a8c7518c5ce4f858f9a141cb215603add6580ab18c83b05fa4aa4a3a96311f093fc67f888329f7f2d5c41a94251f7e54d47be4e6d9cda3554ab0512f849a093c92a4f25906617e43de8f249fe31ed479256a7ad4e4cc28b6d16d103620e29bdd37b2e1957c65ab8a79254257c4a33516da2da20e47f8958b105d45b641a883922da3fc48978f41106a30e44d78837172a35ec41c90db14f243dcb518ab91cf63704a2f8f111d562d5c5408a47105e28d480790d12d125b9c6cd92eb1dca52dca3392a117522e748788bb11ce62f4c96c8e1521f220d430a87191e821f3c61c883d06de0cf432193031ace339c95a946918aa5c346288c3f185a308c0ed829f2349366e41e836f1ce204a40939145055e4ebca5b8830a2db20b41e4953aa25f20dc7f88d7b107220f41b7833d2c6a532c1548831049a093cb5595c124aa20d47898e7125d61f3432193030c2a5a3a951ca472a664a8aab8d4752dd655c277cca47135e28d4868882f201e29e4a268dd91aaa39b44e2843b0b8e4c52772c82f250620cc1d987bd0c621c1477d84d11dca110477c4edf9f8a4332884d1091dbd3fc67f8881b10713fc655c8d7b106e20d441c8ff11fb23174897864322d93fc641a882f10763fc46bd8839250620f441b834310661c1431895751b3635ec41e8833105e20ec41a88390c6255d4382883706864b6c926836f049a093cb558d410e32495472b961a9b371f343da955727663f047678d9b1b723db27ecd24d1fb1586e3fe882f10660ecc41a87cd0a0e1ed4b5493312c363bd48ae4ff19fe256f441e8371106e20ec8c495bd249a57ac41988351072190c62e8ab922d957ae41e883925de20d431987051d9e52a4aba882ea49b20f4977883b068620d414f92db10720934b55861520ea20cc0ed82fd24c24adc926882cab7b204c41c51899af620f41b89189106e56f46bd95eb106a4dd462e8ab922da20e2897c3711079462640d8838a2db2e544d790db14f243dcb518dc128be2a045238a3521a220bc80796892dce39ec7888eab107a20d441d883703b60d0c5ab8bd322da20ec41a87cd0a0e2f4c38c8b95135e436c53c90f72d463704a2f8a81148e434480796892dce39ec7888eab107a20dc1a18c2516ae0a6cac195e121ce2ea4af68831151a1ff487891892c863c4c897944d21e649f44e2956125422e745d88e7325b25c1caa692b5255655c471593f8a2db490c8d2874b2aea50245a18831151e519c7df92a117522e745d88e7325b255328d2c8350c2a1c6441785070f9a57b4ad691d709be574cb068f811b554fe6a3a93f8abd757ac7ecc83b107a0a7c41781db05fa498441a836f2a5a5944b558d41025220e43fe87cd0a0e3f640c38643231238b48d293469af7204c41c4edf9dbe37a2aded5bd107a0dc441d8d7b2b7a20d4419883722da20ec6bd95bd107a0a7c41a8833106e469ca97952ca34f20bc418883b1af656f441e829f106a20cc41b952d049a093cb55959b1072495438c81871c5a469c6d4516d907a3c5441c952f049a093cb5586312d2a49548b64da9906a1f342838da92c35369e41784df0aa61db46d39090a03312d467a4dd9a752558493e95e9138956f64098838aac329e49d49603217535ee4198837107620d4b2f8ee1907a18cc3e6834306e220bcaba87b52766407477096ab10721ff43a38e4d20ea4a0c6bd95a8ad47436cb515295a52a20f44098838a23b20bc2db9522a8c74a84a315727902620f2b8ac6932e295c0e96c93b721de4ad48798c2d21fa30fc62b9702ae0b4edc62e97049c0f0ccc70350bda572556a988c71d26215c663e493b2ab571844ad54e87984a35848ca8fbd25b254ccb6d9707289a516474354ff8e3a1a4ca7f57158ff65c52ac5c7b12b154eee62a8b9d27765c32b94c50727053b560508ed4a9371a4ca4d5713946a39f2869cc5d21a54a5694a93eb2e2555263519548ae473e6496e5295a52a0dc4b9180a7014a5ca40d49719217a4a54b91882f106e5ca441c881306e2029405381a92e3252b441d87b110da063c09184d7245942f685e8832ae535c8c05280a706e220dcb94972710765c4c4179723014e029441b83712e5244744199727050e20c475b87fb082a028441c92ed101e202438e873709ae1ec4ab0851125225524a3d95bd29be38a4a0f8dd90b7e)) (q (ReplayFast.packedGroup 6 0x1fec41788390a0e351c21d871d2afe564c8fc8d3125823d84b0692911b9146c64d790db14f243dcb519455157239ec6e0945f1686497c4198d9b107a4fc441d833918ba30948b68a81148e4c948d8882f1072403c5e98ba9291e0a6c87395c12bda28d48689689169659ac91095cd1066366c41e91b1105e523c41d90e710724fc4941920aab9b47349e590f121e6573453c96a31502403c52390d12d12436c87b8dc128be2d0c5a5966b239a4f2c41d8eed151a51342ab85531bb2339c9e455cd859a4e8c8278f812b994f267e793c8a417190c3e6883b05360b34b3a93a31dde3692a47d16d1b364fc4a2a882f201e20e44d790db14f243dcb518ab91cf63704a2f8b4324be31745408a471fb228d45ac90d11afa5a2491089af21b643dcb518dc128be2d0c5a5966b0ff613a43e48bd3201e30945238ba91fb247349e590f121e646b48ca948f25b22714b8393eb235d523e61290f121e630e44d78d61232a312c62692d927f61e44b838fc5256a42eca4751afa35e4ad28d6cc39177a4aac7fc91ad24153f669418fd8a36329e44d796a3150220ec6cd9455107a46c47768a8d152e436c87b8ab91cf63704a2f8b4324be2e4c75588371ff22ea4876833927e20a6cae088390d2631746128a47105e28d4b3b900f1c4e3a244e28b4b2d8639b48ca90f517a655328d8c83727d627145e98c39135e436c53c90f72d46515455c8e7b1b82517c5a1925f17263aac7fc8d9b18ba309441d8a81148e20bc51a900f21a25a245a596c321de43ccaa690bb2dd651d47de8ba91ac1553641b8ff917262d0c7e996ad173a52d496c9707256a2ea45d854b18336489a71dc74b209d40561679014a8ab206c41c53f19076366c41e93f1105a515441c87050c725264af69575105d515653c89af2d462a0486d90f71b8259b486f90e110623e0c5478a9727e2515486592f3105a48e44e18d9b18ba45b4523883316863ff45a5966b2d4a2ea471d881b107138ee55c882f275228d48078fd31c765164a588b9f176239cc5e993eb25b22e54aa653f19076366c4188eed0f9230e44d790db14f243dcb518dc121be2a04b3690e1151e2a5c41e8f8318ba30948b68a4727e246c45d496cf157206ac9be92f3105e28d4b3b9165201e141c3da93a9169a59acb5288390e0a18e49c295752c7e57b4404880f17a652644e2969b17a62d3441d8eed18ba3094b9293cb1dc2487ab4dcb952d3643c48799175177a2efc955957124161b94a398fd0a3634fc441d8d9b10623bb43e48c39135e436c53c90f72d46370486f8a812cda43845478a971f0620f419c8c5d184a20dc5c98ff9105e141c3da96cf15724df49798eab10721a4c31c93852aea56b4404880f175243b45e990f32cee45949d48b4d2cd65a6c8d85175984a2f4c5d490f121e61c1441783b30a0e45948ca8d6125b2312c62694a12b124fd48ba878d0f223aa499a95f31af21174b54572597523fe487690f3187246c68ca8d6125b2312c62694a122ea1e3475491b0a7e320ec6cd88311dda30e44d790db14f243dcb518dc121be2a04b3690e1151e2a5c7c18c5d184a45b44198b431ffa497c9f88b951d562ea4b92881b10715c9655c937d17a62d2cb6190f121e659dc9d48fd328b22e745d88e7325b25c929f8c83b1b3620c4776882f201e26bc86d8a7921ee5a8c6e090df150259b48708b4324be45b44198ffd18722a3c54b8f8318ba30945238ff910722ea45e993eb146a59dc4e290cb169659acb5290ed21e6206c55c93a91fa651649e591951ac24b646258c4d2e0e1e443c792b51f8a4fc2776ceed10794d2673693a9138a5b8c9a4549594f25094b7096db1c564ffca4a51658a0e16d42aa9522a7cb53149f296e12db64ffc9be54059c2e4cca713c5c70a0e1f2474e8e272b2612349a05677948e59daa2ac9af28a952569548e3a9b37204c41c5685935e5a12b8ecfc51c754886a7596a51ffa4882736ca79135e4344a268e6ca2db35ec41e837122da5c749f5882cae3b5c746bd883d106a366ca4a94b7055220bc8b691070a0e3e1441c86ff0e321a4c941955128f611046f484c92c72154c8ec8ea1280a461aa03d4071bd952566bd971d22da366c41881ab106a20f441791070a0e20e437f86930c864a0ca4a82a92cfe0d4484e8f9925fa49bc8ec963909a21324a008de922ca35c4a8d5495906a190c34987190dfe1f3441e86150e6e359ca4a95d70ffa1fdc75088091d663ea4a51924f1b7e0ffc9588d95281604a48b8571d9b3645b441a882f0f6220e4321928327563e4c22096089b3720e48b68d9b10661c3441a86310d261c6482d844308825c746bd883d10760ce48e38fd9053657048c3882f07661ed47b59696ae3b45b46cd8835106635ec41e883b067220c441783b3107257e438c86930c625c74aba94d7105a4274799851703561ff485995670daa1f3c30a8da72305366e6bd883d10760ce48b688351b363c4c14f95c1206d3c4e8b688390d2620d438c86ff17a6366c7898ff91af620f441d8339184a26bc86d8a7921ee5a8ca9a8ab91cf63704a2f8f1116ae2a045238c5d27d651ec4e28ba92aa24bb42218fd905363cccae08a8d105e28d477c900f0a0e3e14868968924fa461ca698d032542391c8768fed1c5a43ccab393c926622d0c9515037907220bc94186930e321bfca3d85071f0a) (ReplayFast.packedGroup 6 0x1ed428383b32b724c7c98953bb984a2e4c9dd8831138a20b45468fbf135e436c53c90f72d46370486f90e11eaa2ae45408a971b364fc441e96771d124bcc755883710763fe4523882f201e28d47368b4d2d7643bc5d4919521ea13a48b687c910720a7c19c95ad18723f645ac921f173a2ec472f93b721fa2f4c95a8c2d187e473cb868c512172312c62690c127f61e447408fc5236d3d5640d8838a777366c41d93f1107a0a7c19c909d277605642748c25175220dc7fc8b93135e436c53c90f72d4637047aa8ab928be39ec540882f201e291c4168a3521a25a249798eab21da4b6c5e990f303560bf428387c910721bfcadf95ad187227147ec8b592d8a465496c93b721fa4f541d991650f6a3bfc7068cf9269a4cd4aa792eb0b72115c738814b2be6495476c880f0f42074c7ed8849200e1dcaaa7c3b310760ce4adc93132a9e49529eacc39184a20ec4d791cd173a2ec495a8c2d187e473cb868c512172312c62690c127f61e447408fc527aa3f3a9ddc82f148e29e45c993f1138a403c7aa8ab9135e5a8c5408d9b107a20b451a90d12d12519c5a6883710763fe45d48339053e4b6c5e98a8f184a30e486d90f71b82517cb5d919525b24edc7c1916d1ffa39ec9798eab21da43d487e93bb16860ecc0d582fd03fe20e437f95bf2b5a5aa497595671ce24cec9778cfd015657e4177947b24aa1e8485a954f1a464e7476c90272dfe388ab54c82f148e29e45c993f1138a403c7aa8ab9135e5a8c5408d9b107a28d4868968928ce2d3441b883b1ff22ea419c829f17a62a3c6128c3921b643dc6e0945f2d76465496c93b71f0645b47fe8e7b25e63aac87690f521fa4eec5a187b50766141c41c86ff2b7e56b49b4952326625aa4adc8ea1209e39a47c49133243e520c5ce91d91762503482a8c39184a26bc86d90f72d463704a2f8e7b15022a5c9be92f31d5643b4b3b93a9169a5aec8ca90f51cbe4edc87e8a35201e20ec52392b5277630b45a18c3f239e45a4b54970d1e623142b7fce8f1bf247627aac81b10713d3e7a78f550ed95c762d996f4a5ef2d044d790d11872309441d8a79151e519ca5993bb173a5b6cb6f8bb11f7a4ad497b53bb987230947e993bb1872309441d89af1fa651645ce8bb1256a30b461f91cf2e1a314485c8c4d21821e443c7971d1d014eeea2c8c4b27753a169199524a9bb2ea45c989af21b629e487b96a31b82517c73d8a81148e4344b4492f31d564f545a696bb21de43cca6e8b9d296a4b649388b5922da3ff441b8b431f9e3a1495a8c2d2dfe315474090c1216e31447eb8ead1e424f1cb71924127fe3e546fb8e5ca73b20dc41d860b0da2370c9ce90890f1e47ec9de8f9903a6521c82751b7a36e4312a12ca79135e5094a4a96dd1bf64bd4a38512bab1244ac7de536988824da2989c3b31b463e44a0983b30dfe37b49898d8b2a4a505cb2554899e565224424540d8c164e74a0653f1902620e26cdc83b22da29e44d796a31502436c87b8dc1148e366c9f89455157239eca2f91b124ae3bb4a9b8a8d152e4d24b5588390e0a526441689c5264a20bc51a9677201e39b47448b4d25e659acb528b4d105e0ecc8b2883d10722f4c41d8ba921ce54dc14d833918ba30941668809101e389c41d883d21ce0b4416782cd105e0ecc3da95372d5620e43829499105a093419c829b2b8253e48288ed901fe56e47119717256e395c2ab855319e2011cb5391eb2681389e5ca96bb1c4e2d3490f94b3225a482a713d0f1173a43cc5d88e7325b25c1c95a8bbd2aaa0964b228fdaa6934d2441b93eb10594d268d88839184a20ec6cd9257175220dc7fc8b93135e436c53c90f72d463704a2a8ab928be39ec5408eed151a2a5c41e8c5d105e59dc74492f31d5643b49f8833905365704adf9325146a4d248ca90f5201e291c71389c51cda2f4c96c9707256a2ec45ce921f225a59d490c56a78f9a1c64b2196a7230d4d2653c89af2d462a0454b8e89201e436c87b8dc128be291cb6296bb16b22d343e696432691495e8d893f128fa1f243fd925723f21f2461c91b1135e436c53c90f72d463704a2a8ab928be39ec6cd883d27e23174612883b22da2a04523883917a61c1431c882f146a403caba93b321a25a24af692f31012203c5d48fd929322d644e294d3244258f48b689af21b629e487b96a31b82515455c945f1cf62a04523883b1b3647e451a90d1105e403cb4492f327e246c441c883d0c7255d47ec8b5929a6488438295ed293227143da880f101252a46a087c927660ecc8b28bd30ff60ce462e8c2504ca5c9477f8159151a39b478b563d972a5b1487890f32c7a20e441e883b0c7220bcaba95ed295235041d987b50ff60ce40d5815922ea3bfc12d8bbcac7b2a34736921f173a46b4b1e5257905a171c20a9257105e141c3da9593107255fcad48d310d4e57a26f0ce1723853c5e5a6921f27953bfe0a3900125d656e28fcd1b1106e2e4c9f887fb0f9226bc86d8a7921ee5a8c6e094551572517c73d8d9b18ba30945408a47107218e4349882f201e4ecc404880f1fb22d64b198eab146a459486896892d8a2f4cb9251b19b3620f49f8883b067246c441685c7082a47e414d8eed2a6e570441788392d56141c21d871d101e55fca6f95f328f63bfc25087091e2e11b426e91c91bc2424a8fcd3f1236220b420a85c709d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d441d95c7105a06c419c804b1b2e34b43e48d11203e061c091925d270a33ec96b4d1190760ce405480ab256e497495c8d11283134ee41c88330e0a4a7441e8d9b105a06c441d8339106a012c41783b31a7634047ce8d0525de02a4055818501fe4bac95c8de7228a11dc9668df5282a20da69dcd3b1f062d645a08ab9135e436c53c90f7138a28d47418dc128be35f46e18e212c662a04419882f076620e4382929d107a366c41681b117a620ec19c8835009630e461283710c721ed4404880f20424b94b388c5d175246b46fd810102d64cec9c3933925d6383497693351ada3f0c72751ad9c5653ac8d688330c7220bc1d987050f6a40ac9728b41157226bc86d8a7921ee28d47418dc128be35f4a6290e517262e54a2c86b516c24cd45a5937d1c3e27647e284ab0f92141c9d991d91c464cc496b8ed925d658928d6d0f121e63894a9994751cea5a245a58b6128b258c48d692672b12465499a92d907fe46bcb834e25984a20eca288e251ac134ee6cd882d253a20f441c882f2042317441986390e0a4b941b88a79138a28d47418a81151a2a5c4188b5916822ae44d790db21ee3704a2f8d7d1b863884b198bd3107630e46128d3b1bee5b6ca3a927d29d639d4866937d27522d2c90f96d516c22ea496a4d3b9b3620b494e883d107220bc8108c5d106618e43da967107661c1481592e506e229e44e28a351d062a045468a9710622d645a08ab9135e436c87b8dc128be35f46e18e212c6606c45e98c39106a309441d94511a7637ec97a8fc526fa43349108b4b2752487c5d496309a7720cc1d988390e0a2d0455c8bd316b238ac71294eb175234ea9dcc36f23e94b5687890f3235a3a1a69dcd61298a43945c98b9528b21ad45b09335169635c493e937ca0430dc40d881210f4e592ca2e92eb259934b641a8e8f1bd634b4ab5529d902620e27cecf9d253a4082688c83b01fe34448275069833620dc83180651eba051c83486c12a0e34eca7d830b25a9571e14f95c69b37366cb2f837110793ae62728eb9115a4ee42a54dc3a1ee437a80cc9db13b23f142599018a7e30dc441e4d9b907645b46cd93f11b860a6470595b91071382e41995cb024e04a4b288813107156e66e195b90e0a204c41d95370d525262adcd16d1b364fc46e1883b053220e4adc88332b96049c09488132ca156e641c8dc3107656e44098eecab7320c48b68d9b27e2370c41783b3105a20ec14c830d06861c14409883d2a6e1aa4127824d21ce509cacd9255069a572c28387b50c725b3cb38902b1ce244cc9758195033656e49988e0b20e2414417282cb2646199c7574dc390764fc41a18d9b22da20e46e1883d053e451caf6824f049a49549078fad2b4a485c8a08d9b1076370c41c920f0e3a10ec41e829f2bda1c14a3d5141906607fc0ed82fd228252648f28e33207e4c847e64fada41e366c6e1883d27e220ec14f88392bda0d0cad6882f106213a42e395e929be361c3e485072805483e6cd8dc3107a4fc441d829f228e0934127925522da20b490792171f5a370c41e883b1b360a7c907883927e2451c126824f24aa502c1a1882d2bda56b441787050766141c3da96cf234251ec738871b0f42459497593a72a953eb641981ff03b60bf49308fad20224b7c11b827f2741483e4168d9b1b8620f49f8883b053e451c126824f24aa0d0cad6882f22da20c4274920f0f92366c3d0946aa41f20cc0ed82fd1fc64e8c28387c924c23b649fd9651256e483c8808e57274a3bec978879523b21dcc6fc9438a8d7366c6e1883d105e0ecc41c8705106213a441693f110760a7c8a3824d049e49541a195ad22da1dcc74685070f6a18e4b678e7128d636ac97596712a9656d4b25840d1b1638dab81cbb1235a52d4b814dc3902620e2a35c4e9107649543e4877305fa076c1a18fe30a0e4cdca3580ff256e379c0c3920f1c5a37ac6fc919c9b8f371c6e1940ca943312c62694a10f221e343af8ea91af150e641d943906863bcca3594f69a3f312c7b482b31a3d5c762058f4cac6330e461293cb21e2358487991aca7e320dc9f593f0a777499c6b053f1907220ec9f893bb1dda20c44169631106e366c41e829f06725704873882f10660ecc386971d0c721ed4b1b902b22660b3498f945b25d60b9c738563190764fc49dd8eed106227144168a8d1e52366c8b6830d105e403c41e829f067220dc61281ff05fa560cb188ff92a6e3e3c87395c1146a20e481b8bd32b76206c55c94dd059a0b44a2d821326454eee61c8c2527e220ec5d488371ff22e4c4d790db14f243dcb518dc121be4eec5a090e32cda20c44e2882d151a3efc92f8eab21da3d3c55c8a81152e59dc74496c3232a43d4523882f201e28d47368b4d29662e745d88e5f276e43f441c916d1fb22d64a128e811d9a30b461f91cf2e1a5bc485c4f4fa77620e4b8e882eacdb4eec41c883727e2366c41d883d053e0ce484e882f105a06acb3684e902b25c7441983b30dfe56b441d87c90c721ed47a7902b20063bfc8998e0d266a377498f92eb0b7239c40a582e71db2203c3d093bd1c463cac3c68772acdb3e0c4d790db14f243dcb518dc121be4eec5a090e3107220dc9f88ff9175230e4417900f138a2e4c6128a81148e2a3cb368a9724be3aac876971d15724df451a8bd316965b0c879919525b24edc87e92f6a63f) (ReplayFast.packedGroup 6 0x436c87b8dc1105a4f04745960321993b7e53c89c51d062a0454b882d135e3b7c9be8e891bfa4ffca3a90cca17b02ac85e50698156047c0c350219072206c41a902120d207f4a298d9b10764a7441e95c718ba20b40d88ab91ffa34ec5d48291052642d45e98839138a2d644d790db14f243dc1b8882f146a3a0c6e08e7b28be43a4a2e86930dfe51ec22192ed0882592c8f9818d1dde048c0cd81951ed24b84b188d0d13b24aa4a3a80bd1c76418c5c9545da53a20f41b88835204241a40fe8201105a34ec14882931b3620ec41b81db28ba046ca1e925d1d22083c6764d0d94f23a0c5408e751c3e5a249be8d0d1f9150f6810883b106e076c5ca8d9b253a20f44168a35106a34ec14882930672046c08f8e912ca2524c054943d00ca33b48588285151a347c6885069905e20e441d8d9b106a4a7441e902111be0dc4ae38c5d105a06c455c8ffd1a762ea41488293216a2f4c4e28c3916b230944d790db14f243dc51a8e831b8239eca2f90e920d21a4c7fc86ff20b6110c97684412c96063477781230236047c0cd81951ed24b845a196311afa53ac69a5069946a4a7441e83711b3620d441d90212b8e20b40d88d3b05220a4c85a88390672012c41b8b9503b65174091811b023e3a44b2897212b6e524c95b943d00ca33b4858818d2ace0a145468d1f1a223b147c88ed90de241a269acd61298a2e4c7488d352b6e524c7ae90b11d7e2a3476f52e18f6a1f243d54d35907a3a4483194929a2329e44e28e8315022a5c41a90211ffa2d644d790db21ee2ae473d90e91b82517c6cd883b253a20f4ae38c5d105a2ea45e98e3b28ea43347449630a8bb20ec0ed883d06e206c419c818728ba02a4055819529264ae41268e91213a34449308d3525c53e4641c880f1012237c1b881b106721c141d987b528f61aa435186a72bda5c8496b95b71c520a9c85492b7030e559c92e927b1b123e446d1806525c235bc6d98ded1eba56349cd5021ad9e20bc41c880f10124a7441e8371106618e46cd882d03621c1441a8d3b17520a4414990b5138a30e41d987b520421a4ca11905b08864bb422096972ace385c7a295cf1e06365ca925021907220cc31c870525ca1ed41d9880f101220f41b889af21b629e46e18b41157238846cd81b117a62d6441a8c25107643dc41b8b95146a40847418c5d1b82517cb198d7d1d563ddc976964b031a559c091819b032a3e446d191551ed25afc7e28e251ac1365e6c18eb29c4b387c9f24f7790661ed41d9837110721c147bb947b0d521a9caf697211c520a9c95b9567259938ee41a8ffd16b22d0c4d790db14f2370c87b89c51d06370487190e91d5620eca28929d107a0ce461c945f1afa58c4a628e3b1c49571e1b795c69a775b3c69d4e3b94f23a0c540883b135e37eca9992f502025a249be8e75152e3f1454784e90f921fec9fd8e3b23c534ee41a8d3b1ffa2d644d790db14f243dc55c89c5146a3a0c73d90e91b82517c417929d107a366c41681b117a620e441d8339009630e461283712b8e20244078c5d1752365c66e92ab255249046808f9d1a0a387c97780a9015603fc975937d2926534c9108e91106e2e4c89595f09b2f20ec6cd8835253a20e469d882f107a0dc45d495c718ba3ff45ac89af21b629e487b8ab9138a28d47418e7b21d23704a2f8a8117a620b461c8c251b2e37dc66f953328ea39d4b4494d3244255ac10081fd279607f46fb8371105e20b40d8804b07661ed41058211041e498495b8ec31c7a061cab3946d222603b40918da310621fec349946521494f2e5a191cd2c622d2c9e58c4b189a499c5b090f10f225604879959f2b223a1a6cbc83b1b3620d494e88391a7620bc41e83711752571c62e880f10123ff45ac89af21b629e487b8ab9138a28d47418e7b21d23704a2f882d03622f4c19c804b28a2365c080930d2cae58c438283b321ca4ce41058ec30422407c67b8d1b20a5439641d8d9b106a20f41b888df105e20b40d8833900961c141d99339203e061c8728cfb2aea4072872c11f107a20ec19c925d29264ae40e98d23266e085c76d4d979076366c41a929d107234ec41e83711752571c62e8ffd16b226bc86d8a7921ee2ae44e28a351d0639ec8748dc128be2f4c4168c391bd637f46cb820103fa439441a81fd040220ec6f581d7107a0dc419c882d283208443fd95ad24c220c495c92b72ca95066417883b106a20f41b887b50766203c404882d0362012c6f58dfd03ae50640fe8211041e498476192b71be2444c80f81872ace1a4ca118f5d024647b4a918f032c4e1bbc36350e5968635f4a758e2521ca4734ac88edea8cb1bbc9a0556b906a08ec670883b10722ea441e95c718ba20b40d88bd300963cbcab587c90632519441e883b067202a405594932572348c84e90bd1e0a344478e8d3506b255e2a32ce3d031a061cab380ed01d203ac0cd81231ed258c438283b30f6a11e4a3293849a37346c0a35657a5ea54cc6fd8a791d062a044d7968926fa39d454b8fc520322a3c27487c90c161fec3b6563196862d6441a94d3244247345a59630a673366c41d930d02020ce497780a901564adc99c92b903a6595aac8ca8d217a5954ac850bd815242f495b4edf9d062a044d78a9726fa3a24b718ede9b2f37ac6cd8835253a34ec41e882d0362012c6cb8d2d1a5234440988186a833)) (q (ReplayFast.packedGroup 6 0x2f4c32190bd1036582455c83711012203c9778443088206c477690692b8247d40c38a8d146a383c76f8e8b1f6630947fc8ba9172626bc86d8a7921ee4fc440d8ab91cfa39ec9798eab21da43cc62e883b1af63bb454686931f1246cc36986cf16863dd47fb8b4b2d8643349d4954ca17b20e46cd8d7b1fb220b441e883b106e0dc46e1c83d0536206c83451b38f8e1ed48d995a89fb320e440d89af21b629e487b8fd92c0a370c55c945f21c2366c41893f11af642f4b5d87c71072190c62e8f83151e2f4c61c883d2b9e30941b88809101e28d473e8a81152e4df49798ba927d258247fc94d7105a271422184411c1e3e447778b93270a3aac3da8b4316965b0cb818d612102312c6268fd30f224064b4c56bb907a20e41b781210c86535a85ec83910364fc485e8fab107210ec91c89af21b629e487b8fd92c0a370c55c945f21c2366c41887c70c862e5441b8f83151e2f4c41d8d7b107a573c1b88f9113862ea451a9689219a4bcc9d48eab169a5aeca5c8615107a0dc43e38643053e1e84ae395872bda5582a5ccc5d2e0652e45a196190f6a1d242869084a17b3f649f887c71072190cae78837106235ec6cd882d1f2320f441d83711f2242f441d81db107a0bf49dc8f1524c2577285ec24f049a42f4b484f699ed237fc9fa4fd9a7e23f6441c54b990623e0c5478a79135e270c6e790cd297229e4a3a96acae3f4adc8fa5081938a5164b5690811cea5c7a6dbd2ab24cd5c7e53c8831151e3e0cb8f93a8ab9f4fc4ae78db7106620e438293f10c62573c7a9883d06e220ec19c91810d520a7c80e4db7905e20cc41c87050c6246043e392d11f561ed46db86a72b51573eae7882d27e220cc41c86311b3620ec76794cf27e220cc41d8d9b2b9e20b476788390e0a18c44178f770f8e3fc43da85ed27da110c22095a89eef20f4afc93b89d9f20dc41c8719105e20f41b881b110663b3c3e387b51eee110c220964b1dde048c9c24ecf8e0a048478a964b1d9d573e4098838a7e34fc49f595cf1b363d5c41693f110721a4c37f8bd3135e436c53c90f7146a39f46e0882f106a20ecb67883d2b8e31740d88ff917520a6c19c8ffd1e522d64612881b06e24a7455c8f3321ce2e4c73d945f151a43a476f8eab2d8a43b46b0919521e6546496c82cd2a865c1c82790b5256a3b64a3d8bb125da592c5ce956702463b148e656cf902620e2a58c19529613d5e9f893eb1eae366c9f895cf2d9e37dc41681b1106620ec7a48839107a0a6c19c870d0d2634948dc8371107a048c419882f07661ed476588390c720a6c3868f3321ce559c41887fd26d247b4a32950aa37320b40d896f506e2061ab67c81310713d5e7ab95cf1b364fc441e883b05360ce47a488330e1a20d418b88390d264fac416804b036220bcb6781230c7234948dc90b506e2439cab387fd1d0a4cc2b67c8390d2620ec14d83391e9220cc386882d03625b3c6928371030d349641c883525de4adca3d81e92aae42d4692931a9eaf204c41c504d85a60c0482653f1906e573c41d93f11b363d2441c883d053620d47ab90210476076c94e837111be10ec38e96512bda0804679969526fe40f29f8c81310715c6e41a81e903fa399a810c8392b9e20ec810883d053620cc31c971b2d2a4fc4af6571b906e408494e883ca22720cc31c87b52ce1408640988389eaf3d5c41b883b2042444cae7883d00d620e414d834306e25c6c46f909d2bda20c491487fd2bfe41b2810c8392b9e408441d883706863d5c41e829b2b0620d46cd831724b603fc9b38049103a45127abc813107140864199113106e573c41d9021107a0a6c9f891472d5620e43829498aa8b551441a51139072444c409883ca37320cc8dc87050c724b44b3891331eae3402889d29d106d4d9e41d829b106e0d0cac181db106a4d9c7478deb03ce399c761820d2225340641a8d012a5237aa97aced91d895bd641785b32de94a76ae7883b053620b46cd8371253a41a440d8838a0d33d240d890692ca1573eae7883d102620e2a3ad53328cd5a2653c8a351cfa2a0473a9688a60b13a42e393049c5f066c7175021902620e2ae7d5cf27d64082ae7c83b1b3620d481095cf28ea20dc5e983711072206c55c95c718ba2ea45ca8ffd24722d644d790db14f243dc51a8e7d1b8239eca2f90e91d564bd47c193731076408441783711072237cb4a95752bd94dce5a18d7d298a5c0c8e6937d1c3e270c7c8824f049a42f49b94f9186e20ce480e972121620a9c95b9372a5eb29e44d78a351cfa2a045468a97172a20d4ae78ffd16b2436c87b883b1b3620dca3a83711072206c55c8e7b21d23aac6e0945f2b8e31745d49021187230945e992f517a629e44d78a351cfa2a045468a971062552455c90db21ee3704a2f871d11be203c404843b18ba20bc5d4837110760ce491c8d9b184a1c14b4a8f910d5257b435389c325ae38a486690a91d125b14b01927b25624bac2da8e0d2aaa4d94aea8d60a5eb2d0c6be93e52e0647349be96e324824bd4ac0959f27755c0e61290f121e630e4b81568994f254ccb445475902620e2959d6db25655c0e5ce9702ac07309425095892aaa3582765c8330c6e3b2aae7c833105e20ec81095cf107a0dc441c86392d2a55d4af655cf902620e2998c833105e1ed499895ce9d1729e44e28e8315022a3454b8831135e) (ReplayFast.packedGroup 6 0x3c36b778f0d1d463a848598fcb1dae3922b77ceed1b41411638c88310d2637ec7868ea121664112a31c8351eb626bca3196ef288d3e9e7518ea11f4d5b0641b84030f6a57449a693cc9e232d0c61289af21b6544c86f968128be3c44a8e90f316ae20d454788311eb64344b59943f2d82472c8ca92d9223e46ca7d8cc2510765b0c8ca92d923664edc95a970117624354a238f212986435c8648d4f1f62463a749c8370fba16dc283840320fa3a4c937971123b21ecc3d6880d0faa3f84966883708061f74749907d1d464be472552cd875a358c6b692ccad77135cb1c52f98b6e133c28d92f91bd9553696c92b523653fde5d892b51e51518e5ab9462a36720ec6128f28adb3561482e4f29a1f65c0486a8f2121ae353c8698f29187246fa74cd3eb106d3ede7db88ad1c855c1661c8d531aae575c7988c252e093b5e3f58ed71d31345641787b10a0e3452739cd7d2396423ca758f4721e62e5487c8ff91ce53d1ea239137293e3d1ab35d66b2db244dc87990f921aa3c8486b8d4f276e4b64a4f944729d25b42745cb95288d45460f38d38ad9b5c2cb66556f905e4764ab78deca54b31447eb513797524f82b7acf0b2d0d3d8e9578f629e8f43cc7a35705a1f25c127a3d0f91e8d370ea6290f91ce746547a3d0d525b23c849db8d4f21ad53fe6aa8d5b29fd436662b90d8a1a7315c8694fd798ae3f5a6dacc5521b1353e62a90d2a1e330bc61f566b969a59aa86acc5d21a953aea7590f0a7c34f848784eab9d5643c2876d4eb21d93fbe9f090eca1df4f84877544fa89e3fba9f3d3e7173d5166a2c8b9e9abf4ed46af5489a91220baaa5d54b105d52b6a56883cab0f1fccac3549ba93620e2988d311105953c6a788fd8a2cb45944174f11a1c23c4275ec82f08863af2831c12724aa4adc8314d5fac1637a46f6840d1abd3af61d38ebd250135ae12790b0a4ff110c93f4f71a51e20dc34986ff105e16dc20187eb25961ec47b892fd1f2649bca0f8de91ad6353a7b8c8370fd63dc29bdcc5526f5386e1d083b91c3538a633685449e7f20ec949931d1c5a0b640c68141209d3dbe41b86ff2aa21a4ca03d407106d3d8e7b18de8a09b0c24124904cadaf16dc7dc83c11ada35a426396d72921455697788390c865822966c4ad20f5447e95a8bb1173a447c9f34da3905e20dc3d887eb2e2157662db95d8ae2320dc2018e4128263a8a725c5a31c95455e79e9520a59720bc2db92caacf707a4b3d55479e6a551a89ec3a7227940262aa8559201157662ab83ad2bb13cee1d68f3aa59714449654ed38b6e0ecc3828ed2a7e713843fd877f0f8e1cdc8fb53e3878e152aae8c3b30b6e1ed42839660a19b26bc41689c3247243327b1c4e31ec54fc630b93229eb73d6c9f8883cae330ff4255847aac971e1498e50c3a1862a5a8f0c43b23c2592aa16c8371fc250b27adc83910263d6ab4ad69510713d6e1b88f5b2e32574441c93e327e63c54b1a824f049a4954a059156a7e720e47ad93f3106d4f8e7ad883310721c1441783b30b6e3b4c9f1883aaba33d6cb8c83711062574414f88392e220cdcae088330e0a20bc1d985b71da61e5c3d387a52abe4b446d192cd22aa110c3778f6f1bd15c4641c8f5b27e620daae8cf5b10665c6441d87a72ba15c667ad883310721c1446f882f0b6e0ecc76997191eb64fcc41b88330e0a20bc2db83b31da64f8c41d833711be0dc414d94cb1a825784b5587fd10625c441fe9169081a11d43778f3eae33455c2218eef2e31455e4198705105e16dc1d98ed311be4b9496887b5259a45a48ab8e290f3e36d279fcd910d8d36d63cd8db51e7e37b2b6fd6df19cd4256418840d0b1e4252b4bc7cf0c2a4f7c26f874b2c7e554a9f9c82f0b6e20cc1d987051da6100c9f99697106550b6a16907cad2f20bcaaf83b30f6a5a5ab88c833105e0ecc97297109c5320bc71492cca3e347c441753e3906620bc1d985b727c63d1c7144ed387ee3b4aae8d5d1105d527ea4f8e72a227291c86851bd8c224d5ab1dd63b23793d9e3bf8f66a17b52644165149905a1c748a44f5b86e23f64419882f07663d6c41b870d2a8220e27adcf5b217a3f6488988389eb73f64419882f07663d6c41b870d2a8220e27adcf5b217a3f6441788392b1620cc41c8639105e0aa43d38dc325993d6e7ad96f510713d6e7ec8833105e0ecc7ad870d2a8220e27adcfd9217a20dc7ad883922274bbc419882f0f7a0ecc382844308823d1c7148de91be61324ae18e572b160bc409496509eb720cc7ad870510713d6e4198fd9105e0ecc41c8f5b0bea444c89b8837217a562c41c863925d61cdc41787bd0f4e1e749ee8dc305e241a40c7882d1c5a1c746989149254a45426e1c839228e57b4126824f2d2a49546ced069105944de41991370e0a20e289bc82f106645a41d98fd90e6e1ef441c8f5b22264b342fa91371bda44646ce879b2701366e15782b11b3542f640988389b374954a9bd2b723094fc64098838a0d34bac2d98e70a12f1f5484b4fd9905e20ec6bd8fd920d220f49f883712a6d4fc66bd883d06e24fc441c8d9b1af63f6441d9069105a190c85e8dc3106e582422184411ddd41a6418883d06e23bb285ed0bd1fb235ec41e83712a6f20e420a93f1107635ec41e8339053654dcae086a91c9942f66cd93f11af63f6441689c5107a20ec14d83391072))) (q (q (ReplayFast.packedGroup 6 0x517cb748b591afa3d6c41a8ffd105e20e4ac5883b11be1f246d28e9910625c9c6db881d1ed230e49f08ba9101e2024b2d925f03b630942db900f148e4fac5e98a3521a25acc8e58e7321ea312c62695891bf20ff41708e8f2db154f64e28a3517a64344b5991cb1ce6423c6258c4d2b1253ac1708ea713b654f4879959f172a464287acf5b1ffa423ca75881d107630945ca9447293e2ec487a8bd325b246cab74c82f1072562c41d8f5b11be1f246d28507270a4f8474c972710625c844078809103a36dc2db89af2d46291c55c92830e321854b74958b10763d6c3e48da50a0e42a49c2883103b6309480789af2d46291c9eb83c92722475411e9555207e0804b048b952d0a530c6f984e51d225042a61c5070f920f248ea86150e324a0c78692910df245f43f791a31c9a480c2458fa2ad0b2f4c4d790db2cb65a04a2f8b4324be20c45d4951d21e63d6c9eb8ffd24722a3c4e196852d665b0c8ca92d91e524ad45d89447298628d486456e9aa4e20b44e28a352dd2416c7ee82a7275e54dc7f2824f1d223b0c6ba4fe5905e3a6441c958b10765c9c19b81431fc95ba65e99609172a518a6bacceb1ae93f7630a883b1ed21f247ad8d412c7e3f74b468da11db23ee46bc4f6985365782a93d6ab2a4e4a44adb8f60a7c320c441788392b1620ec74c9727066e36dc40e8ba9101e202455c89af21b65a8cb2d968128be2d0c92f8c25201e291c7ad828504fe44145e993e10e961d243a392d72b4a5784a4896ab18723c34af9883516b23da47fe96e91ce54f8674c8f5b17a620c441788392b1620ecb938db7103a2ea4407880911be2ae44d790db2d46596cb40945f1686497c612900f0f92291c5478da527c210ec22084430de21bbc41689c5146a4344b599669242e403c4d790d12d66271428390a91eb62f4c418958b10762ea486d965b2d02517c5a1925f184a1f2454786151faa185480789af21a25acc4e2958b10763d6c3e4850721522f4c4188ba921b6596cb40945f1686497c6128a8f1eea097435790b321353dd65ca8f472d8643cca318ffd240a1fbcadb8f7504ae2ef48c84fd5a11a13947ea909b1a82095c12e829b177a2e547b0951d2d863c443f790f3232a3ff47ba92d91ad1485e41a8b591ffa472c84794eb21e6485c14d8c391ce6312c626958905c23a9c4ed9458a7c320e488288df103a36dc4189727105e141c3e493e10e323c34a3d84e52d5650429f0cab9135e436cb51968128be2d0c417900f148e20c441c958b2e4e20ec74c8f5b103a237c3e48da50a0e4f8488285b7245249e489a96ab2a4e4a44adb8eb8a7c320b451a90d12d6659a44e28bd31b6e2ea440788092cb6497c61285b7106a2d647fe91cb211e4f848799217053630e47398c4b189a56241708ea7203254f4acf8b951ad95ba651a96e8a8b3567c86491951f9e4b64a2c8ff6a40b39348d192051cb2396c730841ca8c730944d790db2d02517c418883b175243445a1965b24be3d1c879900f2d665b0c30a87c9151e2d5c6b391cb1d260a6c788946319ce527c96c97049d271854af0963f1f6336848eb54119faa426a90bcf5b17a60a14418883b066e2ea40ed87c9151e26bcad295e1242e50449d1933718722e54753959f1f613c369418719252251eab90c24d2e4136de4098838acd7530cb354f479d565b0ca9996b2a36730948d98f471b6e4ad2b8ec82d093a5c72b68d4c32da152fe41b883b2a3e52fa9d8c83b0e6e4ec27bdc2b705724072877cff921dd46468c88d69935e46cc95a8bb1288e530ca9990c89d3320e4b9383711d3148ce91992fa9d3320dc41c8693105e562cb938e991d6e4a3c973907b0e8e4ef274ccbd3105e20e4ac58c25107620dc34988090dfe3fe42db840317262ae44d790db1eb620c474c87490e8a1d1ca4892b11ad244fca3d8b430e321c6c41a8b591ef62ea47fe94e52d02596ca2f90e91afa5474a6290f3232a4b6493890d51e42435c6a793b71dda30e274cce9917a620dc41c8693105e2024ac586ff2e4e3fe4283900f0f92100c5c98ab91eb626bc9c287b50f5a3c3441a8ffd146a3a4c41b882f1072141c3e49385146a3d6c78688351ffa2d643da8b430f5a3a645e9958b184a20247fc900f138a2e4c55c89af21b61fdc3f987ef1eea5c2cb40965b28be43a46be94c52df643cc73a96b32396511ca5a92d923664ad45d48bb09d2753947498d631ada276c4ec84b5096612aca16871b28f611547f492faa77b20eca3e829b0c221fec3e48f5b1b4a49949bc913305b24ef283dceb70dfe524489e92ba9f4f3e9c41b4d6d984a2d6486d965b21d22d0cb40945f1afa5314b7d90f3138a39d4b5991cb288e52d496c91b3256a2ea45d84d63906e1a4c40486ff0b6e100c2ab83ad1ac635b483d84af259a203ca164f0d9d3220b441881ab105e20e4ac5883b106e1a4c37f97270a0e1f242018d7b0e321854b6b8f0d157226bc86d883110725c9c74c882d106e4554a72965b105e141c3e493850f6a2d0cb40945f24be185420186ff2dae411451a880f0356063432194d70e3235ec3d68a8f17a6562c61288091ff2403c4e28b931eb61ff43f78f751cea5accb6196fb21e648047fe8e2b288e530c8648a470256410a715c8371ff252d496c91b3256a2ea45d8520196ae48048e58f3d1d9238aca2394b525b246cc95a8ba91761) (ReplayFast.packedGroup 6 0x20ba744c6ff0d2651eab39cf0b2d6259cc74456e1adc25b6c9ff4db7a2321fecac992c126f150163e49404a3ef1324b1c4e8ba32a527c7fc8e8a9b8f371c40d8838a4df2a3c4188f83219d4ef677793bd1bd1405e3e48737202d4ec641b883b27621fac9375017a7be4cbc80b4e998152061a6e3c8392e4e371c94787fb1d323d6c3e484e9101e0cf48fb883b03b636dc3a587490e8a1d1c77792e71c2e52444178e1b0b6e0e9c94091a11fd24afca6d93fb22de37b41fe8d8908fe1be42538d9123921e3470285750aee579429890909b6f3a647ad91f71076076c41c97271b8e13a43e4928f0ff620bc2db8eb70a0e4b9c6db95a7103a4ddc930947d23c64aeca48907b1bde0e9c70d914525723a447f48ded19da44146c451f79072562c41754db859a0dc46a053779eb620ec0ed829b26ee0b346a05409907613a43e487fb2812536c8fb4db7902620e29acc8350e324d6289ec443227953a65ab88351fde43b4a7491caa61f10349874dc7907220746e38839105e3a644188db72e4e3b4cb94883b0b6e1f2419b972127c21d2c3cf92d71dde3b141278def1db2497468953e18c724ecab94c6392e51371e41c881d106220e4b938db71d32371c9f093ab1e12046c08f94ad1d2242c441c97271b6e20c49d58e991e12047c08d948b20ce2d644078dc727c23da474895b71b4220243e3938b0c2a5a3480c882f279e30949b88643157226bc86d8a351cfa596c5a1968128be497c5d48c39151e20b44e18dcf0876430cb588bd327d62e547a390f326d6562429f9012a0cf20c46db88392e4e4eac6e393e11e12046c74c811f1d2252b48589066a733337c9cc945128b1419e55c89af21b620c441c9727146a39f4b40945f168635f4b2d925f1d32371c9f08ba91ed230e47ad90671ffa2a3c41689c324725b34b5891cb211e53acaad8c2517a64fac8798b952a99556e41c958b105d4eae4188e9910725c9c6e393e11b6e4eac05580a9295a4ae4aad54c59afa3094a6294eb21e655349be8aa3154a5b8c9e185a52b3e499c8ca96e9a1f24b64b7453ab9d32371c9f0883110725c9c5e98ba91ed230e44178f5b20ce3ff45a18a8f157226bc86d882d138648e49f5970b172a5a04b2d945f24be28d46e790c31e8e5ac49d58737184a43ccaa68b590c2a3eaca7e53ab96862ae44d790db105a48e44e1970b2d02517c74c8dc727c220c441c972727d62e545478a35218620bc6e796b12cb6497c5d48f47101e202446f8bd325de3da461c8f5b20ce3ff49d588392b1620ba9d5cc2521e655345ac86151f564dac6258c4d2b121e34a9393ab202657cc2e0917ca6d75b0c41690f921aa4dac86b8d4f276e4b648ca8bbd177e1b8c36d8507215247fcb009012aa9b3094b618e732396312c62694470f220b84a4f8bb12b3e55329f0c82f1072562c41d4dc7902620e2699cd3325c53a9e7538dc71bd9419e41c881d107220d441788130b6e185432187c710625c9c6db8e9920ce0cdc7b493e11ace1d2c3c9879f25ae58fcb55968f099e367c8184d67905a5c9cb908f69106a1c643e386150c86359c8b9953b1e7a521408d811f24ba4adc748807b2b6e394c6d087751f62374c37886ed2e3237b2a42c8350f8e3c24a9b80ab01520a9ca4254fd8e9653f47775485a90a5aac74953e1a7ae20e2833c839105e562c41d569390765a34b49530fa61e1b0c3729066a8b34df473956e9a76e43546a790d726d720747904db790623a647ad87c9105e141c2db88392b165c9c41d833703b636dc3da95d1076618e43828ed310260dc49c295751ed21d243a38eef26d658fca48927f22d24f346dd93fa9b6f20bc41c958b10763a64b938831184a403c55c89af21b65a8cb40945f2cb61f245238a8f1eb62d0c92f8db7103a20244078ba91ed230e4b74843b0882110c4e28eef17a628d486896b32cd2516441788392b1620ec7ad88df0f925ba422084431dde36942839385103a20c4b938a3517a6502c37786f1117a10ec9778e991b6e3da49f085b7135e5a8c5238ab91fba0a9ca3192050c2a20c441681ab1eb6076cb9385070f92100cb6b90451e1a1ff4adb932b049e3a3c6bc5205a40a56dc1278e911a4e35d2902c6151dde48147b0908ca8c71854ac5883b1eb61f246d289c5105a20c47b481db2a7645cc6b38fb128c63cf43fe95b7172a3b2412790451f4235e2a2cc83516b23ff48e58e73211e312c62694eb05c23a9c80c90f328b13c366d091a322b535e6693903eadd33a6441888392e4e20bcac5883b1b6e20747b48c39066e2ea44078809157226bc86d96a32cb65a04a2f8b4324be30942db8507201e291c7ad96e90e961e4c96b963f2d562f4c6bc8e99106220e4b93882f2b1620ec6db96e90e962f4c19b881d25ae5aacb1f8d410f261d247b48c3911be2ae44d790db2d46596cb40945f1686497c61285b70a0e403c5238a8f25061c6430a8f0d2c1242cc7268eef23462e5420892c5138a390451a941321a237b477596b31ba25834b35966f1b76432423689da9af320d45ac8ffd146a3904a0990d12d6639cc62695891e621d7c6bc83fd0dd64ac2b74ce99106220e4b93882f2b1620ec6db881d1ed230e45d4880f10122ae44d790db2d46596cb40945f1686497c7ad8c250b6e403c3e48a47151e5ba441a8b591ffa35f4a9e8b43157226bc86d96a32d02)) (q (ReplayFast.packedGroup 6 0x452ca0e882d03564614b2082e721ba3b649a88efb1e564d1432892331c01598e8e287fd2c7e598a78ac83d053e3c546a0824f049a056cb2754bda97a53228e1d1c32c553aa675493409b8730947be8f311b855676419882f2ba23ee441d88312b3a20e440e8813105e20cc31c916327661a4c3da917b0df63a8483b93cd1cd620c42068839105e20f441986392aea141c90d852f2239486e4198831105e141cacd921b0a664472735d65d1ebd458e41788332ba220e44198fb90df618e434990ff0d2620cc41787b522f6141c31c88310df613a4a3b87fb268220b485a86ef22c63bbc7359129279a533479e840d01ca394490d559d90723ee4409881b06e61e743d387971012203c3d0959ca0ef1a4c41986390df617cc73590771b8a38747b9932d0dde458aacec82f107620f414f8833107218e441886fb252a13a475b8f2d0d2643fc3fd959d106617cc3058dd320ed5676ace82e722de355c98e91790f0a1e2c1d58fe11d523a5c20986c6a2df20cc8bd883122de51dc41694230ff620bc75b93cd299a4254200840d0ace507c71b83ab2c824e348198efb1bba156476c8573109250b4779878d2cf9567641887fb105e567478793ccab3b4a5474a95931f6e4cfcace517ba2f620ba796c5bd1e5956869479283292217b4ad04fb9907220dc7dc881d1036204c404880f25824a5441d883d0f920cdc41988390c7220bcaba93b3203a56b435494fd2a5620b2a7ec82f0f6a141c3e4871d1f6e4844a7e8eef0c161d9420893cd2c2633a498386c6a58351dc41688391f72206c94a8831014213a43e48813107a20744198639107620bc28387b5276655d43fd95ed1d7638b49748e43081a104c96093cd1dde39ac1d586eb1b9a3dca7dcc837107620e494a8fb91dcf0dcc40d879d10261e9c404880f0f4220f478a8337053e1aa4126824f2bc2427492a87fd251238b40d5882d272e20bc416871d2806102c7738eb50db236443708f2b1e9a15342729206a25f44bc0c44fb990763ee441e829f106e20c41b988391036566c41b883b1c924dbc4188833107218e44168d472c0e138c9489694a3875a544e2548b907a04a40938e911e295bb694a9477105a028441896ed1e1e522c8e14f0fa8ee20b4418858f081a38dc944548ba79a3a54ace53ada6de04a409391449c9320f409481271d223c527dcc81310713dc6b158a47105e28d480794c9287d597641783b30b6e597287fc83901424bb487f882ca6ef371c7ad87c926ee1fec41c972710360dbc7b8833d1c0a20b4992882f0b6e46647dc8e49259620ec9d682fd053e03fca9893a302525944748948b0ad23c3c84a82cd1d4d3dc641c972726ee4a3c41b8693105e3dc475b913d25ce4ef2965d28f2e4e371c4178eb725ce0dbc992880f0e6e202440992cb2d76582c99685550ab2345430896469c935c9c7ad8dc710363814416882f23320dbc94091151c923f8c41d81ff028203fca9881db275e04a4126928d2916462c9ec4e059c0a51da9bbcdc71eb620c441c972706de4ddc19e8e05105a445441d93ad053e050407f93291e2a4514126812920214dde41c881b26ee371c41c972706de20c441b8693212220b48aa94130dfe20bca5f8eed18722ea44d78a472e26581490a96a3146a434480796cb21c24c942db8da3184a0a7c7ad82fd1ffa2f4c0d58ff908062e4c55c96b325e65474879913f25da06340a08d631f4d44fe6e38ba910122f4c37f8ff908063a2489f92b10e321c6c5a1958916b243ea88ad7271c0a20b47ad8dc7105e466472493250b6e3b143e49115274a204c40d95a59b8e0dbcb1a87371eb607fc6b5833d250258fc6a0901d2852569412692552a6e54c4738906f296213ac81d937126ae0b8c9f84e499b8e0dbc41796931076392440d92812c7d3816b93833d1b8e0dbc3e48f5b0e3a10ec9eb81ff102658d441785b72332141c7dc8ec51c0a0bf40ed829f2b0e57b4a3d9105259e445481792bf2e1e1e546fc8ea69c0b20bc2838dc72e4e0dbc409963527ae10ec7ad883b0e6e5aec88a8e05274a35acb5e82af05620bc48808ef0ad7b155441d87b110121cdcb938f5b1b8e466421d871d06de57b4a3d95f3101e44c4b5e8f2aa2034adc88050fbad8643e48e59195288e43ea8aac1ab106e1a4c37f84031b8e5c9c1b788352a76190c40d915507821e5c3d094d7250206349d882e70282561cb778fa6a6ef204c41c5091a7d620da9fece2d27f94b2641a9359251e18547ad81db1b8e0bf4777937928121d4496495a0aba720d414f83371e2a3da435495d32d1d5a4e4178dc7053e0cdcad68f5b05fa5a4c72493a2ad2720d43e7861526b256b47ad81db1b8e0bf432195272d1e137c3c895d30eee1d14af04e059eb6371c41791991076141cb1c87b12bb21f24404882d0e3a5c74702911911b61fdc3f796931e561aa4af94e05ae3a1cdc9978d149c9320d46e387372a76141c40996392c6a14b472450fb97624b6495a90faa7f752dc41855c59b8e3d6c0ed95c49ac720bc28385b71b8e1e5c7205413907220bc28385b728261eb46b1569da4aa0622b70d6e12d3944f637f913c9ba7374c3bb5533aa6659caa6dd325233d4a0615782b105e254da9ffcf4118494856b899214adb755f490a5709acce4852b89d7132ccd5a0eb419666a1f743ec8df97089b8f371c41c8fd92b16) (ReplayFast.packedGroup 6 0x343c7614e3390760cdc719928b25714d666e5959d285a20c4417883d10760cdc0ed8287107220d49eb93592a76190c30a882d1e7a45cc05081ab215a3c1cb2f922b230a549cb209061106a185432187c90a0e55d474a9332a0c3418441a86150c861f2441785071f02569c720874b26654186830803d015e4ae4b1f926ca0c3418482e8d27266e3e82999d63f2d1d372e4178dcb2382562c41c4dcb905e4a546e59333107143ae2ab90eaa667141c2e387c909d21fec75b954921ba3a74999941f252257a4af24dcb905e4a54ace91c1285a372c5ca882d138a48b4a048b591572291cb159709201e5a0c51a94c9289e517c71c96332a9a30e427487c90a0e597c41d883d0536028475d90e71c5e509c71681b3034e0b3c16682d12052489c9d1904105224b8aaa6c83911be141c3e484e91e5a2ae4523962b2e12403cb418a352992513ca2f8e391ffa597c8078ffb050e2ae4aa6937d26c250faaa6c7c9175220e44078c25107620f45e996c51d5643ccaa68b430f6a4ecc8bd88092c961fec62694a11e621d7c35488e3261d592eb748ce72c965552a04d59d107a50b441c86432cea50249418eeea8131f3441d81db281148b641c959d285a20f441a87cd0c8620ec0ed93592cea3bbca04cda52811372e41c9295105e372cace922d1072237cb2f882d01424a5441786930a0e50b441e883b066e1f2427487fb251e0a6c9bd90e71c5e3aeca138f3f069a0b3c1688e2d034e56bc9a09029244e59e29bdd29526f54a3e41785070f9213a47968eb70ff620b441c8693101e2024a3e928f0dfe100c2db949125763a24af995b3074e49fc85a8fe92392120479e85911d4a03947288ded1c9e500e2069092a6c354ac546522d9072237cb2f882d01424a5441786930a0e50b441e883b066e567441a87cd0e32590c916829b0806582479f845926c150b641b93eb285a597c418952b10595ac654788311ee25ac2ad5c83929225822b74cbd3107243a4b628eab232a5ba2a16d42d105d372e38e86930b8e141c3e487fb29fe372cad59402a85b50b43d884d7106e1fac41c86930a0e46ac41c942d0f6220dc3f586930a0e1bfcaec92fd23fa501c3a8931ca35746ac2db928f0dfe576497e92d3280e0e9cb30504b81be412a6e5c7c90a0e372c99992baa85b4a548e0942d25ce5672a16d2950a0e51f43e484e91e5a50b2973c5070f9213a479687fb1d6e20ec41e829b106e20e4349880f10124a3c20192e7285a18443a3926526f242a46d2913305b23f849df9056a85b3adc41b88390d26203c40485070b6e4a3c37f840329224aecaf983a7285a37948e456e9a1e65ba28e0c83d06de470415782b105e24c228e0c82f238256749a58b432cb220f41b78ab917a620e494a8a47201e4664a3b88312cfe350461c8ba92d2e3ff489c882d13861c7486e962b2d06141c929945f24be5bdc41d8c231e821ec439b938f16b235f46ed92ed146a5324b5991cb211e44dc74590f325b243e49db8db51e42435c95291bf255a2e54a238bb125d24ad26edd12f23814ab641c8693255a51ea9c7c7370f92141c3fe880f21ba1c7430a83c92d1a4e3c8ea88091dee376ca8a8faeadef07fc41e836f1a820d2c14382fd03b65bdc6c793a12a2e525c11b81272c224a2289cc1ff050e0dbc05090ad035648ac89c91852c820674b45851724aa074481f903d200a398ab4bd1c1107a0dbc6a087fd2cfe567441c88352d2e20ec32195d2ad2f20d43e786150e324d641b796972aa61394948968f0d824ed4208882d033248aa825c03f0476412aa3bc83d2b3a47041b794772cfe3c546a0883b02b60574a5b9289106a04a409381ff1d223c9c92a81d123cd51de8e0883d06de51dc9d6882ca5d3576467351c1905e47044188837214e4fac41651c1906e20e44049295101e141c349883d06de1fec27487c91e5a470441680a11d7638b4ad792e91c8615349a0840d0ab21c549a291d9232e33d4b7e51c18ff61a4c2e3871d29fe4702916c83528fa4d64b3a92baa6f75544b8a93471c5a3aea9a5d34b105d574e41a87cf107a0dbc17e829f03b635043fe86152ba550d6a1a937aa69720f4ace934b106e466428387b524594d2e417934b1076135c3f585f90f7a1e847a1534b905e4a5441c934b0f2e1e9c3ce91db107a0dbc14f86930df61c748bd8fb72cc5476e41e836f053e20e4349959d05fa1bec41680a1230a48ac0948127105e4baca4b91db2cca1e5c8bd8efb27a63d7c76c961ca69720e4349959d269607fc418883d05fa0dbc41785070f3a1e5c3d0965d1c921feca4596ecacbb20bc41c86fb2cba492cb60534b90721a4c4178831107220d49a587a12abe5682724c83d053e0dbc72492129c5319bc7144fb9a99259caa86d50d105d44be41e836f033244bca96567f907a0aa4b3f52d18e0a4b42a0dd255031147c64e1962aa67f171c99f559dab3a47c441955b38aae56cc1dc941aaa1b0ec4a8655d18d5248c2acec82f2cbe5674ae888329dcf171c72350dd8a0e1f247db51db83564614b208e0f23b5597e1b8965f1079567641788392b3a206c86e883310723b9c7dc86930df64d4ca4d844722954376a95882ca2971ed4a1187c92b513b9e7dc88390d26567441986fb10764a5431c881b10261e9c3cb8809101e3b9c87f883d053e45ec7af93d31f3222d43f291332b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x20d46bd8831238a413c0d886150e3202ac77887c726ae0d4492c813b21394d5e778883926ae58fc7448836a6af20c477888390d824d5c7ae84eb1f3e04ec09c92dd22223a447448836a3a3474440d8838a3a3474441b882f286e471473c819901420dbc41a883903123aec8538e0f1c5a20c472395511f0a35447b74f85906a3e146f64f25ae2a4d1a8e8c82f286e47146e58e79033202841b7883510720cf403692ff2b2a474479281891d76429c09381291c1e495471688311d223bc4b288df51c8e44241438e9f03a2445ca9f82751a563e1a884c8311c1e401476c88330c621ef4a86910922fd3c966e5882f0a064bfc8e885a71db21ec484351d1a86e47148e888391e4a20d41b793ad10720dbc66a8cdb055e59443529230a75b50bc41893ad2ba20aa4a5b55d1aba2451a9d6c8171071474641c8f25220a20bc8e888330f7a20d43188dcb25fe3b640cc94bb286e471473c80a106de062475d90a70252383c71688311de2391ca8693ad20f21fd484b5109a5064422792c82f23a220cc3de8199238a0284a1b836f106a20e47928fc122663ffc126952f283547466e5806d238a02840cc9595286e0dbc41a8287016e3a6c0ea91d1238a0a1c6e5833d00da0664aca8e9b03aa50dc1b788391a5e09d41269255103639c28e8d1d1299e06248538127025249544188e9f1de23a4483f94b6a99f20e431894cf2a5e3ffaa03d2ed089648ea84cd5ef213145b6b93916caa0b1aa48e9504fabde48d2a1bc8392b1620ba8e2c839106a190c921882ca7df51e411e93eea48b3a3c92252f58672383423992f50289550641983b32a813ede3e495ad1f6e3a748e256e1a88e5b84a2553df8e960aa43e793de9c5338b42e28eba9b3305bcb1d8830a0cb44648ec8ded09be4192abfc82d093a102cabf8838a29b10d41fc86991fb217e4386934d229a36627b9ce2d0b563aea6dbd4db1b6d4a4e9498ea10c2a13a491e8f731e5a38a438b8723286d45de98c91769a3320ec68c8101209d57f66fe8f86adcb5b9441d504790620d4482356438f9a391cb2195fc9f173e2ca825401a802501c7cc95ad265d4c166a89304a37720bc8349246a70335449c053dd9fb244643ba93dd23753ac67ec91191bda55cc305835126f220c26b9d2112b314926b4f90ca9ff74bb4225935eaa0b049c6698cd706de54126f3cdcb2e4d49a69348de69f733a0c523900f1f715bd653c94f321ee58ac6e08a47105e28d480794c92de9433e86790df1ff629e487b56539c5a170c9af4d199a32594a7ecd7271fb1359641783ad2e4e3f646b292491ae63ac29c0c8370d261bfcb938fd91aaf355c6ac9406a93b5c9c4188fd9223237b4a4e93809f5f5c9c7ec9479280237b47d786872ad9405e3fd97271fb21cdc3e49301202e455c80d572790725c9c9779376ae4f5c9c96588370d261bfc9d888350e32371c1b88d1510760a7c9bb96f320b5345696588370d261bfc2018d950daa1b4468a52c9888a0cf421d882d1b8e502c6b58d9b0252049c74892daa5df111421d882d25de371cb2f91f4a5975c9cb2f93b11b8e4b2cac392c9105e597c6e392cb1eb646649d89692a5934b2441852cba59620ea9c0d3812d1a4c9a965d2cb222a20c26cdc36f1b3536d69db8db4a7634ec441c8dc70f2e1e9c41785b71fde3d6c8cc902f274a570c3ce965f1036204c9bb95c7024220ec70295a52a624ee4055883101523bc4b2884e90ff63adc84f910f23793816702882ca76320e441b8dc70f4e1e5c41785b72cbe3fbc7ad86ff0d264ddcae3812110764ec48f09500a98f35646ab8d31298d3cee6aa8f3a9fdf5c9c41c54f58d2653d2911d0ed24463fbab4fca472d3d36d66da91bf25495b4e39b96d2a85736d4952d2a52855397e72f8ba917613ed639b8776a857435c790d65f1e41512ea2596d12856511a806d255201950de4198835286e37b47da870b19e95386a70883cadbf4654b6f8e8aac2f401481a4dcb9b96204c41c542d88c63beaacec83d215a3bc41b7942f19b6451294ac04725095a7e4178a352d3d372e6e5881b1071470640d88389c0f0a3c18183671c0d372e6e591c11072562c4174dcb9572372c94a8a472b3a4704a168831146a39fc417900f2c2e599c929945f2cb6141c41e883b184a2f4c41c87c926b23ff4b2f8809101e237cb908f69175230e4693871d1f6e53f45a1925f1ee233746718df9255601a40cc952b2876270c07f96b11e9659a4b0790ed1c5a43cc8758fbd1b8639cc5ca8b590d26456c9c8919b0fde5be27b8cab91b964a54523959d238250b44188a351cfe20bc80796172cce494ca2f965b107220f441d965f1012203c46f8d2729fa2d0c92f8f6918722ea49ac8ffd184a2a3c5e98f711b9620c4b2f952a9ee3270c7b896b127321c7446f880f1012597c3e48507107a20ec19b81db050e18549c883c9047a4754726874b054e3ecc6d2903f20ba080476190051d22018c9048f972b1a549c8594e4d8792237c9c886150f92141c7db871d2cbe20ec19b95572c7e1aa41278e4d2346480c7d18ded1c5a1214244958f25124e147c08e32a70b20b438e85070f924e143a38eef08223d343a49206a7332d649cc8e73298a499c5ca941d8d265072a7ec7c9105e4844aba93b31dde58fc35394fc9a4f372c418965f2a5620b2719c83b066e076c1438e331a4e) (ReplayFast.packedGroup 6 0x3b6493795950f6a391c05b96952ce24b44a168d0b105a44cc83a91dd1b0202fc91f8d2b1db54d6ea84881b1b8e597caed883b106e5c840cc806d1dbe3d2c75d833722b6237c4179575213a34fc9378d37261259446758cf11a3a391c14381db26b648fc05b8d33044d456e72395db107620dca8483371b8e20cc8ad828703b648fc88681992b2a080468492449c8f5424b2f95db107620bc6e388371072206c46f806d03324bfc76f97212612391caba82b510664434678928a9c8f20e440d9509105e597c6e381992bb620ec41b972100da3b7c7a590a3106a1f349848e0f1ee63aec19b926f11be555c84e86a90ffa054c4188e470c2a5a3aa84cd711071538ea71959f2a1150b6233942cac931f1cb24510d906e01b40cc8edf1d224432aedc8392b1620ba8cec4e923394b4631c92d0a46b371c41c94292a220c440ff9235231a4bb49f58e89105a498caed94b0a7bf20bc7ec8839215e1a4c38c8dc706de18549ef87cf23c245b47da92ed29221cec26484e50a02412496190b30252502c85588310a8a19a4a1050b3a7be478441c8fd9215e3ed4a4885010f9e13949618ea11be645b437f86930e32371c1b78615216619a478d854b1bc636bc7d7956322e24574a224fafa7023ebc41b4fb590721c6474450b390721bfc34987191b8e0dbc30a8fd928f23a84a108d57106242cc8b851e190721c646e3836f0242478474453df9fb2371c1b793df1f6a3f642a98d5310721bfc857869328565244280935d1be950ae41c87191d113ed626f87cf1fb21dfc30a963f1f6943c6878942b21b24ffc85c8fd6a8031cdca004e6f9fb2081c7374f29a95e3ca2b17ccd519b658ba6a4cd491a8a5012a1bccd7286d56560cc8dcb2b29436686c90d6a1ab435486b5467a2b6519a9fed55d27f94d6e10a935a9d833b047ec4f638a063d8aacbc1992b2d34862e38d20a3df1ec48f752699b9649a2ab9d5731fb153d6a7a8838a25f52bc8974d579aa2355aaa0c6ff2a814c166aa9304a447488ca744e899d1220e2940c89d25015c86b908d70aca352bcb285557aaae35c2850d4af214145368a688369ee7597c7b94edf9b964f42a70d4af29c15c9eb938edeaa5b52bca965429a95e50a295ecdcb257949be6e592bca5b752bc96d521d9b964872953d2a71fb14bfe6e592fea19f433c9375293a6324a4a97ed63b2a354d6e10b950703424d6a790ca351f71353e87c90d51a9e435e86b8f209b97372cb93515b9b965c9a86dd72714f226bc86d90f69a2f3d047ec50d7a95e435a7bed4af1ef936d6a578db4a85752bca1552c9a95e4b22b74d4af2dd150d6a579434ab3b52bcace50d9a95e43627bdd4af1ef54356a5790d49ddb52bc7765145a95e4512b1ad4af2c693b46a578ed0abc352bcaf050e7a95e439aa3fd4af2bc1532ea5794ca9a8352bc6a05503a95e540aa7cd4af29f1524ea579492a84f52bca135563a95e451296ed4af25b945c6a579170a13b52bc84e501da95e40727becc232a3e36d47be9562a2bb1ff48ae5563a88e5102a57c8131071519e41988351ffa2d645a188311f064df48e5944714f2519c7e78ff9295d51065d48ff928815566036833d0332556405095629b0349d46c04ec181ba037c7604d1983320ce468c947f1a2d3f86283882ea86720bcacc8f7f22a61ef41d594331d4141ce83986c69fcf074c7f354c1a98249aab22cdcb2e4d341e6fb85571bd6384476c8d06a29f20cca86914f2c895ad69af9289024e3d2a7ddc8370da23eeab4ec1992d39402636890092d6a3f82881c4a5016d5c8e03097232205405e41685c7202d44867cc833d224236347bf500fa01e20bab17c8371d2258ba6b8c8131079546e41884e90b8e102484951efa3de1ed47ef88329cab4bfc1588e549dab066476a4f379062137479b9092a9a3383c2818188a67f597c99f8f72adc329e4b704df59aae20dc4178d950da21ec4ab74d218e3a0ef420a849a9cdf39bc409883c9cdf335466c8ef1105e597c3ce8e6f1a421ec49c08df5101e20243d38e1b2ade356ca684e1b906e1bfc349882f0aae491c70885b509925244af98e1b1dee37a4a8d83f91ae236548458fe0a9a320bc3d893811eb620dc34994d10e32456a690ccd519b23bc441b86ff0d260c3441b965f0f421e9c9f595d728020bbc8dd882ca7fb491c97591bb27fa063a737c79d10362ae466a8cd91de220dc6fa87fd0fe639bc6908ba9267a20bc9c088370d26597cad68f9925fa47643d89513105e1e943d391f72b55544e4179381106e1a4c97e91d90ff620c43f997272b0e1ff48078a791eb61bfc4d78b592a261cdc3b4876327123ce47d28df72a8e20b479d83bd0a3255942a5551398463d045e988371ff22e4c51a8e7f1cfa544c6e0945f1cf62a3c8b388311f064df4979951d21e65b148ca92d924e220bc61c8db52ad24fac95a96eb138a2ec473a94672895534641b956f1ab64bf49f794d11a463bf497d546fa29251baa1bccd9261135ee6bd87fb286e20d430a88390e320dbc9f9883923a235ec41a96750ff650dc1b7916d02421c648e2874b05520abc1588ef11ece5c7c95b8def105e395c8918d5f276a16bc6b253f3abda1f1c32193f323ad35eea1b91c506de20e44188d7b2bda206c6cd4d7ba3a24714a1b836f22da20e46bd881b23e935ee8e8943706de45b441c812123c2)) (q (ReplayFast.packedGroup 6 0x3cb48c985591d5210342ce90929a9f371c41c8d4f1b96597c40d94369b97371c0cc8d4f014a20e46e5812d2cbe206c0c64d4f9b8e353c41d83392c9220d46e5905f10724ae48e18131025e046c92e8ec31cce4ae419c836d292642746918d3d2049399ea838e671a46555a8e1c8391036592441a8dc71b96417c6a7883b25720ce441c91c3105e44ec8ad8ed5105a171c982965f280e524c944909d283a3e3c0d487fd1a8e105438e8e1925f63bbc6d6929e9a9f20e4ac5882e9b97372c53c957d2db620e46e38199201e592441a8ffd22762d643e4915b17523fe43fd86931a9e470c7f0967518725524a3e8c25105e20b44e2962b1b825bd48709633297a35f45a18639103a1ed4aba93b3267e56a48cf8def291a5ba45c9806d27a259426a7c8391076562c4174d7d9b8e02848e18c3922b63fe45d48bd31b9606646be90ed21e6472c847919525b24edc6a790fd1896313486a82e105be434c74d91bf2882511c5c9806d25fe0a1c9e895592d920acca9c803d21420c7cb2854bd948e456c51a94bd138a58ac53c96732bc62ae289dc8392276562c4175675ab1620ba89dd15b227620b441c84470e3a3a2289dc8392276371cb2f93252a5620bc27496750f923cb4407841322b61a643fd8dc710124cfc78c9093233e1534ac990091afe37b42ac859d1d5159d641d8df12c9220d48ad8dc7107259d4a558d4d00965c2476a80a1036220cc098811b1d763b0c1b6950724c653ec9b14d4dacea20ec41c880f1bce0ce4209915b0d321fec6a68df11a96592441a84e91b8e20b42e384470e3a53fca4095b1212638648b08f4d220a1bf437a88331b3236146eb853d0a6e20bc82f8f0124de37b468c80ff00ce3cdc7618e8f0f5a585c8935675a2b659d46e3883910360dc4a955675a7d620b2b24c8392cbe20bc28386432c9220ec8e18dc70332141cb3a91c129aa428ab3ac4e90f92456cb3a955127b65c5477791d927c555266a48eef0f92171c8ad9549283a378289dc81b1071470e8e18839053644ecb7283391b8e4874a2b8e071d82038407192e3103a509a703d15b27d6381c41c96451eca338c8e194571fc2371c050913b105e066414d96e51eb2456c3498339106237ac89d8dc71072470c41794571eb2412c2ad804519ba413467191511fc2028414d96e522b61a4c19c86ff2b82420ca3d90b51ea23e540fe955719f63b1c81c95769bd737ac6fc8cff201638b43fd87c909d2564cad7902925f642d47a850839b8e118c2338461210644cc9a7504d9eca515c7f08dc7014220bc8ad86d10daa1b4c36791d9209a4fdcb2f8eeca7ef20e48ad869310621fec3e484e90a9a152c71693f71e7a568c93655c190360dc4ae04e07acbe3bb2826d3eb22b53d968ad93eb2386591414d913b2dca338c19c94571eb2012c7b28deb1b8e412c099904d0142381c78f82912d5e597c84e4f659b8e02840cc915b10721a4c67f86ff29323d92671cce119c641647ac964523860a6c89d96e50672496c07f8dc724de01847619457243a541c41796b70166449cafc95452cbe0b3c84e5059a2b6470c0eb8f5905aa079c82c86d719c220e414d913b2dca0ce4671925b1db23f7c1808dc7033220bc8f78dfd22a2515c7f080a1243a541c7038693027e34e437f94991c2249cc8ad88391b8e470ca2b80a105360ce467186ff0d2652647ac81e703ae4874a838d3905aa41648a88d431a3a05a4abd900b04fa39947638cfb2aad49ce9398847016e0a44843846708e611c42dc947b20fa4d148ec8ddf1cee3d74206929b10614546b2291c328ae371c0508f5905360ce490e95072276381c0cc96e503b652ec8a896c9007a0dc49c151519d8203840718e9b060245444235457a2b64fac416521d86da0d3484e55079c0e0ce4a83921d28ae49ba704c1b306da0d347045383853601b476f9144a27720e4ac5882ea38720e44198639238644ec9c151c3a3865294419883922b61bec31c86931b8e066487f965f21455c268ad88390df618e43498dc71036066487f965f2145470e5a0915b10721a4c41986392386291cb84964514f255f46e090e3184a1bec7fc8ba91eb20ce45e98dc70536597c40d8eed157220c4546900f033243fca70945f22ce062489d925f244620cc6e395f9105d488e5ac8d7d105e1ed451a94bd2ce6488c8e590f327ca2e4c036972125fe52ec12e824f076649a476c8e2323d233aca8691d9016e366420684ab1ced4f968ad8ff917524f94b7091952882397c7944f59907220d4321915b1eb24bb4b044f599eb220e441788352cbe57068ad86931b8e066419c829b1dda427475d8189214620c43fe8e2d1c1e590a7acc81b107157e641c833922b60a6cafc8f590d26597c77681991ee620c485181892b82145cb2156c980da0a1c05b54eb86de4262876d0ed29d63fe4b644eab972a2ea4755529790622a3c94b5113946a444a73eca351cfa4344a994edf83323b7a8adc839105e456c3da95db107620dca8483372cbe371cb22881b11be2024407806d03324bfc9378edf2e424c2476c8f4b1c1e3aec68e950d2aea42740a98d371a7e20c49ad8cef221648347018ec522ca4bd470892e508e2154c6f68d991e4533be9ad8dc710360664aed883b106e54240368edf2cbe5c84984915b11be20bc7a595752ca233ac6778cf1066e555c3548ebb25fe) (ReplayFast.packedGroup 6 0x45b40ff8df11a6e371c95991a1024e383c706900106de352441787bd1072591427284c925325434acc8d5927020cf48b895630ffa0abc778806502923664abf812706de418c95b8f5d1c6e0632accc36f1a9237b488c860b1c7e1f24ac387769be30bc441c8d491f8e52446e3812122da049c707836f105e0ecc38287bd2bda558c41b93810bf239bc92a8df12b323b8ca1994f522a644a43328f99216a37b488c8f3d1b8a56b476e926aa343383480092b31a6e371c1b7882f076635243de883923421404264950d1df64a648348e57031e20b49768e2d22be51bc8a487c92b96561c9ee51a1a00234dc6e3836f1a9220e47e3882f07661c143de949123420aa47788df122d635ccacc8ee327fa20b489490691b7645a475e95dea34320e469b8d491f8e524470690011b8e0dbc41783b30e0a57b428391a129324594af993fd101e20b483491692912543c3f78eb122e151be41783b31df638fc9759069031e20b4716871d28dd38366a4882f0766154c2688e22a0031cdc6a44d37acbe34dc6a7549b90724bb4a4d4d379a9234dc41b85f910721bec349950f2566066441787bd200238340309225295e4d346ca8ef11f321f9c36a86cf23b23c94a95904f105a4abc71485cf0b82580487f8ef70f8a193c8454f25905e1b548ec92b310623c9491d84e91cf24dbc0508e0f26321f242a6523ba60a20b2792c831105e1b548ec8d49256620e40308d7b03fe019c7508dfb1d1e3c9441892b31a9220e434980611af6066441785c72bce185c91d883925da526a91dd23b29a2477c7228e309e4b20b473c936f0142383c92a93191c8a3c946919322a95f52bcb9150019a6e400441c88370df61a4c87f863910714006959882f1a921ef40cc8d37106e17e480088390df61a4c91d81891d76534471693412a56054c4168e9d246e3dfc8da90f11d414d0641887fb09d24acc41c96451d7638b40cc882f29a248ec69b88370df61a4c6a4950f0f7a4d046a4883710721bec349882f1f3244847dd91d90f9215329a0c1451db254348328d5b1ab23eeca3c93410fce194c9aa52af90721c7434992aea46f3e64178909ca0033524b228149200248da832c8310ff613a46a4882f0f7a54348328d99280534de9598199105e5914aca94bb2cbe4a244188d4f22e234dc69f92b303325914036965f25fe353c94488310ff63b64a5d8d490f7a0aa439b9563225e3b7c0508e3f105a4c1497e4d3f9d7e3aec8978d3f053e39547c695789d7f1fec6a792ff1db220e4b2281992976352497680a1014a20b470c8ef10e3a10541de95ed1d7e41cc8325289ac8a0664a5d8d4f22e2054c94496b5024e0abcab1571d905a1c74b8e52b3903620e2745ce8b25664652a17d42f19aa5672811c639107148de7cc923720454bf697e90649a9320bc6a78d490c2a20e438c8f4b106e1a4ca718fd9107653ac2838f89103620e27c4c36f2b0e3e248d186d1268e38b49af80a1105a50749eb54eb9a9220e46a78f4b106e1a4c7ec8e7929d620b48e988309a93353c41a8f4b106e20e43498d4929c620ec19c8fd9053e07fc96d836f2b8e561c28391771076352414f883525b60dbcae385071e9620dc41c869306723f64177936f251220b4716871d1f6d45dea0e882d214e0284418917726be594ca6d8f3d1cfa564c9a0950724ed50766a4883b2b8e20e4b22836f2b0e07fc17e829f1e9620dc34994e306723f6438e941d21ba4abc6de8e2d0b8e37dc7fd88312936539ca7652db903620e26a4cf4b106e538c41c883b06723f6441986fb1a92353c14f836f25b61aa48518d491076353c14f883906720dbc84e8f1918720b347b9883125b61aa43fe88331e9620dc37d94e31fb218e43da85070f9243fc8a78189263245dc94982f32b263cf49a090b52029428e85196f321fd3c665e9883b1a92353c7a588371e322e4c5a08ab91072591453c8833053e0dbc51a8e7f21ee58b46e0945f2d86529c96c8c251ff23dcc54690cf1c42497cb7d90f3106213a419c92db0d5242743fe8ba929c63f649db97012c8620ec6a78f4b106e20e414f836f1ee620c419c92db0d521c742e392aeac8720b4050936f29a24c64b2194db1b620bbc17382f32b2620d45ac93411e7a53c4a9091cb247a3cc4b6f52af8a0e3eda7b9cd491076353c14f883906720dbc7a5883710661bec7ec90a726da1a4c416871d0c72141c87f8f731f6d352640d88389e3320e478c843b10663d2ca4d88369e333f6441689c51a9e430440d8838a183591453c8ab91cf23c827a5c8391036353c41d8fd900da3b7c19c829f25b644bc1268f4aa9c706647ec56df97a65b7ca714f9ba16a1c747cd4e7d86d634fc84e4de79bce29e473e4e819d0251a486090fca1e3356c2689064a1fb43f4878547d90621054a3e85c510623c646a492aea9c74b64a718db49e433c8441750afa15e446c7b156a1819e5a82a53cff9294d5beeb6196faa457423c8774d4f9a9e20b49f5915a9a9f353c40d88389a9f353c6e388310332597c9154d4f9a9e35c441c4d4f9a9e20cc89d915b1b8e508c70b933f103620e299fc8390c721bec34990ff2cbe4cfc91d919f2b1620ba80ad01521cd562e8ad8d4f106620e437d913b09d21f246e385072b160dc49d987b51076202499f874b1dde0ce4aab909d24220eac7c787fd105a5c24a95854d2b26))) (q (q (ReplayFast.packedGroup 6 0x353c1b788351b8e20cc05081ff28620c34704950321824dbc75d9255034e59ea8acd159103644ba8accd4f06de20d46e38833252a45647788b431d0659a47fe8b592396423cb2c925f17a620dc5c9922b288e527c96c8e152b5e355c86082ef26dd355e41c96451a9e0dbcac38dc7106620d43e4929522b2352441b86ff1aae20bc050819929a23d0411a823b29da20c439b965323393d066a7836f106a371c419929522b2352441c88370dfe355c7418b4316b2472c0ff8f4105fa3f9c8064f41987235247a090f9172620dc4178bd31ef956be61c8d491e8243e441c88370dfe2e4c4178d4f06de02840cc94d11b8e2f4c611951f1b6a4304a008ebb2b5e519a883d0a71072353c6e388331a9202846bd92951de2441c40d912ea20f441c41b50a780c2027466b8cd11a9e3524853833d1d2242b471a8ed110623d743fe8371228a532c98c874b09d2424c96394db1b324af2853c839106e1a4c6a486ff1aae20bc6a790c1214e20c404e8d4f0332594c1b794d11b6d441e41c8719105e352432191070f623a24ad584c9285936de6a487371b6d430640d88389d0720bc74190c1135e591441b833d1a9e0dbcb5c89c5105a371c4198d4914f228d479096232bde02ac0548fb92e4e5a248b892dd1af60484a078a8d13b627641a7834b1d2207fc18880f11f153c8641c96b91a9e20b4790881b27713c8641c964514f25ae44e28f2110362ae2860c8372d7227144168d4f1b8e20cc6a4964514f2066473c90c1014235ac0369595050e58ac4188a8d22ce5a7c8658aa52b024904aae95fd2b2d3a0eb5c89c5105a353c51a8e83151a544455c90c12e4d3a0e74196b9138a20b46a78d491072578c38c947f0c2a4a0c8609363215d578eb5c882d035628d46a7836f138a371c419964514f220d4af18ab9214e3ee40908e991b3648d2741d6b9138a591453c8a351d064a5ca888ab8a60b20bc2838d4f06de20e415495ed1a9258d4b1f88310b8e13a498294df2bd2361cab750dba1b626bc41c964514f253946e0945f10362ae2b5cd6b9087620e2b5cd6b910721c7474456b9ad7246344178d4f06de38a40cc883725fe39e4ace94b7106235ae6b5942ea96f0f246a7836f29a220e46a494b72c423b9c1548d312bda566caf4559d9a9e4bfc73c95951b8e20cc143806d033220d494a959d10622a3473f92411a4233847c34d2190723484a214e7f905e28d473f962d1072591453c916726fa206c55c52ffa5fe3b6441c9645033252ec6e38833050e01b46a7836f105e5344714871d1a92270c84c84151c324c447a68f3d22064a14802803f22e24d0c3fe81590f62424c2969034a13328d47418a7910622a3c7c1909922ce49228c6d6b9231a20c427487fb082a353c91c89af1fd6591455c96891bce270c9dc8a46a31b26bc6a7964514f2403c1b794e5231a206c41c518d957246348899672aa0b20e49ef8837067a353c6a48831296e0dbca8282a920395ae641c871d1a925ae41e4961f1062171ca6393150f9e18543fd84e90e6e57d2b5ccd4f1a9220e4b228a792d723afc3548693106e58a4a7780a52d7202a491c89af2c8a270cb4454ef90721aa43498837067a371c419962f2d72353ca7792750562555aa77c9c310721a9c35186931b8e20ccb22962f1a9e352453c882f146a3c8474194ef252e351c9488f931ec637cc1b79308ac5326bc3e487372c521ff49ca90c724fa20e46a796290ffa35246e38833106a07fc38e85c720364c0406280c30c2e409417582e92bd949f6a729296a72b20d4b5c8d4f1b8e20cc41c964514f220c454684150b8e4e5430b860b1a4249f49be91672d465c2c7fa89c3018a4e4a9cac83109d2171c20a8d490e6e20e49ca93791b0e37543bf95fb223145666a788390d521a4c41b833d25b9587eb0f9159014251fab0fd6231a9e591453c92972c3e579c853936d23e1579e4d794e4a8ff353c6a494b705524f7c1b7947f106d588eaf78ab89a43127c6904ebf9d7e028475f89af018a20d4b5c8d4f1b8e20cc0ff88392c8a29e48078a3529ca4a5cb3990d1148e588c30b95e69d7f5ae4b2289c31d7e26bc91c96889d7f353caf7836f014e3afc41c871d1d113afe41b928910623afc4174dc79a9220e46e3882f256655048ad52b3a5660dbc6e38f5b033220bc69b94d126be38b40c481270252558c41b882f1a92408c8a155639a9220bc3de92b31b8e3d6c0cc964525fe52ec94495631d223b647bd90650e9638fa69bd2b306de20bc6e38f5b014e34dc6e38f5b0142526c4164d37906e4a2475f88309b8f4acc6e38d3710723dac0948d49105e1ef428b906a9ed73354669965f2611371e69b8d49105e1ef441c8dc70e0a0ecc1b781291ed657b46f784c91df641a485e4def9a9220bc1d98def0aa613447114def907234dc6e3836f1bde35247e394911ed637a4094882f26d23504b1f87371a6e4acc6e3812906de20e43828d49105e45a46e3836f10724bac834818f105a5c74716871d24a23ac28b4d1691d62141c9fe5369a6d220da7b5cd371b8e04a41b7874b053e3dac41c8d491a6e334c7e38cd11af63b0c6f7949125225864a4c5369a6d245346ce4f6b905e0ecc6a487bd256620e42648f6b1df651bc9768e56a933371c09488390e0a5264a3d82e9105a42d47748f2f04324a1a69bcd371b8e400470691a10242) (ReplayFast.packedGroup 6 0x48441b938123764f7c6bd8839106e1bfcaf690db1a9e371c4198d490622012cae3951f27de5c6ca00571f9072436c6a7881b2e3d55f641c90db1a9e227415782b110365c7ab6dc81b1071436e86d89c51072591453c8a472db6371c5a1957d220e26bcb518dc121c6353c419916d03fe3ff468b8e8317a6403c992928116b2540c8e590e91bf628d4b7a90d12cd23c2c84790ef19be0bbc7f9883717264e046aa90c1288e4c8c55c949f0c2e4b6470a9047105e352441c883710124a9c9c087b10f921fec4078e1b2da5411e823946723523a8266fce831b8e2d0c9408b59239620e4b228a79148e5b6cabe9107135e5a8c6e090e3106645b47fe90e921b62714b7a9669211e43bc51a950319be37ec6a7836f264a403c6a487370f9207fc5e995cb237630e467390bf2502540c6fd9107107259146a7836f264a35248dd8ce72b9630e47418dc716862d648e58a79148e5b6cabe89af2d463704871883322da3ff487490db138a5bd4b34908f21de20bc3d88a3519ca403c39b87c91a2e2f4c3fd84e91d1a206c9ee877328c22ae49c0878121763f3c9f3949f25b2385487c8fc5067a353c6e38833053e0bf40ed95c89f8b308c6da92b517522ec285fc831151e06ac85f89db1f8a276285fd0bf1f9e4f9ca4f92d91c2a39bc9c08ba928d139be7378deca8d3345c87c8b4317a63f3c9f38bb1256a36d4a348c2321fa57149cf52819a9e441c9ef88371fe6185441c871906de4c946a48737105e206c8dd906926063504154928127f535066a7836f107257b4b1f8d4123463ac27f9c36f024e04a41789650aa074c948838d490e6e45b46e388332a06575c7f982351d1e37e46aa833d262e1ff43fd8f34a62f55cc98b882f1a92591492392eb1a0d3fce7418dc716862d648e588392c8a29e452396db2afa441c4d796a31b82438c419916d1ffa43a486d89c51a921cdca8195d71fe6384c8078f0b2d0e59a484790ef2b3e30e46a7836f264a07fc68b8bd31d020b8c17793d90c16236c3088d511bda4e0481d93a517523a2c96c8e1521f2502c41c91071a9e0bbc1b793251a921cdc3e484e9101e1dcc41787b120d23cb477d9131099252446c4540b90622a3ca05882f146a1ec483490bf2a963f3c88286ff27ce4e845ca8c232ab94f666a7836f10720ba4af682ef05c63a0c6e38b4316b2472cb228a79148e5b6cabe9107135e5a8c6e090e3106645b47fe90e921b62714709900f1e165a1cb34908f21de352439b95d718724c940ff8d1717a64f644188a8f105e28d48dd87b120d242fc7e793e7293e4b6470a90f926161bfc99e94f928014c2e61c8dc71a922f4c41b8b95207658fc98593a524d636d4b638efa9d033a0c6e38b4316b2472cb228a79148e5b6cabe9107135e5a8c6e090e3106645b47fe90e921b62714709900f1e165a1cb34908f21de30e46a78d490e6e07fc68b8bd32646185c9ec8831151e28d485f8fcf27ce527c96c8e1521f23a845ca930b17523a026aac839264a441c3e48dc71066352441b92a727de355441787b123b2202470d96390e361324a488e88aabb4c2c6da4d519a9e0dbc99291bb1a913a868838d4f06de352439b8dc7106645b40ff93230c2e4f64418882f2bae30e47418b4316b2472c68b883917a61a4c37f8ea11a9e0dbc41793251a2e35245e98d512aba491c8dd928125d6049c09493af2ca2348c5c994e11ef93a86750949d27020ffc96492b12882360c6da94d92b0e308aa4ed1071a921cdc6a78dc7106645b40ff93230c2e4f6441881ab2bae1f2441c9119293a528c7cd8eb2aa0720e46e39107106645b46a7836f264a352439b87c903fe0aa4186882f0f62540c41b938110124a9c84e8839220e20dc953916d1b8e20cc4178d4910124e043d893250f9208f44078e1b28f2356cab7509da6460b4484e90e71f323ce44078e1aab9720e48839503270220dc8b68d4f1b8e20cc417830d05520dbc99281ff1a92572c8dd951f27de55a49918f9905a24272a81d10722da353c6e3883310720dbca818e09061a0aa40ff952d1a824a3412782d124aa206c99194b11ce13f167e284ab1cdf182ca4e50db9a9e20e486d8e6f10364a02737d10722da39bc6a790db05624adc17482f11a921cdcaf0836f1b8e20cc0ff88312a0a51f49ec81870c2e5a8286dd10722da353c86d830f05c639bc9f588372a5a093c92a8d492bc21cdcaeb836f107257b4b1f93971a6210ec38e947b0e12203caf98d412c8a4c9419e8dc7106607fc41793fd20d23ac42058eb31b261b846c6951b1e564f14ac294291aee097c81d94b10289436e6a7910722da39bc9f588372a5a093c92a836f175258fc41c95ed1a92578439b95d72c8a4c9461c8b9508761c7453c96db1b8e2d0cabe89af2d463704871883303fe3ff468b8e8317a60bd486d93fd05fa497cb3496c319ce530461190ed232a185c30a90f325b24c8c5ac90f9276e08ec8e594492869578641c93eb106e353c1b782a92bc257b4b1f882f1062537c2e384e91b0e141c6db4e6f9a9e0dbc41c8cd519b60abcb288e6ea20f441c6a7836f26de429c0508ebb01924fac6a78dc7106620dcb179062a20f206c41c50a7a14e2ae440d8838a14f271480790a7220e58aa877d0ef1d5558ae6e388392c8a29e4523957d2c563704a2f8833106a28d4a648f0b1a9e028494a8ef122b2)) (q (ReplayFast.packedGroup 4 0x371eabe882d107210ec41b8dc7106658fcb178d4f103620e26a7c06d067a353c1b7819924de5ad49448e2d1a9e0dbc41c957d105a1c746a48415262213a43fd815521264494b1d91192bd2182cb0a95eca51320c49448cd1014e5a72b1fd57d105a353c6e388332c7e514c0ff9242ac7f353cb1f829f1846597c41b95f72c6a30e4b228f8314f255f44e194f321ee437c6e38b43135e20b491c970b1b82438c68b8b951d062f4c51a8e1f2782497cb618eab21e643e47418dc7168620e4b228a792afa270ca7990f7135e20b491c970b1b8228d470f93c12d8620bc6a7829f18461d2c61c8d17175235245e993d72bae141c17882e927fa405c6738a8f232a433496c8db5256a2ec4b6893a92db62ae2b1fc8392afa57dc41b96352cbe58fc19e901d049a093cb8e8d4f1a92495441787372bae141c9fe9572ac6b353cb2f9634abef20e4abe882d2e3a20dc6a488310b8e4c4427487fb2bee20bc3d89304abef352488c95f6aafb55f46a78e7921b555f6b2f882f0a0e55f46a490db1a9e5c7c66b8cd319b6593408e91bb20d24c0c8608d490e6e436c6a78dc7106620e48f98d7b03fe0c4402593812c7e45c47588df91d1e498ca7d8d40a703371c4198d49107220dc9c08e8927de498ab8fc82f0a0e436c6a78d4910725c7c66c8cd52ca2) (ReplayFast.packedGroup 0 0x8391ae2371cabe93eb1059))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000800000000080002000000000000000044000000824100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000800000000080002000000000000000044000000824100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000800000000080002000000000000000044000000824100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 59, 86, 90, 157, 175, 215, 231, 235, 251] 0x800088000800000000080002000000000000000044000000824100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

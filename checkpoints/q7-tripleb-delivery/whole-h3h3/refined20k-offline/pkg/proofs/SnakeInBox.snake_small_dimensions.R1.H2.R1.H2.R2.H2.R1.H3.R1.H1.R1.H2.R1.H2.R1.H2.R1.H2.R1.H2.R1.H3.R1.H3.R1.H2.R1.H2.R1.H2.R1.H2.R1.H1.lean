import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631461883)) (.fork (leaf 0xbe1642b847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0x1c61ac32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x16625449883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb956b236)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3184b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15222414809)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11e88c)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1da344668c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc78881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c29817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c678cb)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12622c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xba1540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10218428821) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4e01c)) (.fork (leaf 0x11518f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x202384688a1)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xb5563234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ae1642b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744c895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbc5712e0)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642a849) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b45582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc3d802fe)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842f851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1141df)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ae15c29817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61b43584b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431845) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x15a2744680d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0xf21642b849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1131ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d439865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758730c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6588f)) (.fork (leaf 0xce19431823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11b806)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63857)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19631c61883)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba56d236)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x1b21842c855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444809) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xca58d240)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b23544c859)) (.fork (leaf 0xf61bc3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22844c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc357f23c)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da374688cd)) (.fork (leaf 0x1021842f85d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e478881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35462855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf61cc35863)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xde19c23827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a472869)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xce595242)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18622c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434851) (leaf 0x139842))) (.fork (.fork (leaf 0x10c14b) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x106a0b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ae1642b817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x102a03) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4784f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15626c45883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1a233c668cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x121812)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842e859) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa33462845)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12681c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac2582b) (leaf 0x134838))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a452889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc157b2f4)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc738e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x122894)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xf21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61d439853) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb8569236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x124898)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631461883)) (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3446784f)) (.fork (leaf 0xe619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x73066)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb9d6c236)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b234464889)) (.fork (leaf 0xc21642a849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba354668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xda1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x19222424809)) (.fork (leaf 0x1722844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a23346288d)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023f478881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e634c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0xde1b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b63346588b)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2744888d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4d897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21642b849) (leaf 0x12781e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6589b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4f01e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c436851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10114b) (leaf 0xb5d64234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c678af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd55a3246)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xee1642b817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744c895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a472865)) (.fork (leaf 0xf61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c678c7)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xb215c2a849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61ac3184b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842f821) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x85)) (.fork (leaf 0x19e27c4780f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c629451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x123816)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc2f83f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744680d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232463889)) (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c578a7)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124818)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c631c61883)) (.fork (leaf 0xb215c23817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c4784f)) (.fork (leaf 0xe61ac33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x79072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbbd702de)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21642a849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61bc3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c234467891)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14e29451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219431825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b21842c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x105145) (leaf 0x1da394568a5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c63867)) (.fork (leaf 0xea1cc32835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758723e)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xce19431843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb6d66234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e43a839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4346)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe15c29847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b899)) (.fork (leaf 0xde1b435863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e3346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c668cb)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x13a2544681d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121892)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e31c61847)) (.fork (leaf 0xb215c2a819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd618c2582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca33462845)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f87d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464859)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1322240c809)) (.fork (leaf 0x1722644a889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e80c)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6d05a)) (.fork (leaf 0x13625449883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb8d6a236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca29451825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd7da8248)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22445a6888e87930e4c543437b93c627a41bd8a80878f206c5168996878b2cdc37d81c510962044436439795060d4414d439589be2bfc270439394fe232c4aa89368723234c0e2416f82de1c24540438985ee0b021c3c59f150d0e06407886c86ff1ad4538437b88e614e21bbca810972130403e84eb03990dce53b81810aba07ca1b4c1d90f261be43794367830213621b2ca33142d0d8e53b87110ec10d8611582c086bf10bc21581cc86bb27cc4fa81f783ee29da1adc00913de291c52f4359950e2894520835486af1ebc1a6435594362a1a1a9ca7101220b3407843519302260c0e2434d914622740e7433d8c1609240df82b6867311d42d34337920e242c0e743358e22260c379433394ee1dac59d87648663046c08e81cc865f2bd43d6432d947e28cc2d143258bca166a18fc59b063b0eec1dc81c286370a0456c827c8633225453d4317876e0ed40e143159e523ce210ec21d1b010c4e10e8d7e862308746be430f843a35ea186c21d1af104f609e8c96861704f464a4309827a324a183c13d19210c1609e8c8e830b06146444303830a321a17fc18519090bf60c28c8285db06146404211842231aa173c21118d10b961088c6685bf084463242d78422318a16ac00b18b50b261378c04858f09bc60142af84de3002156c26f17fd0a9609d8be284cb09945e942a184ca2f42133c267178909c61338bc284372ed4138821b174d0a761388ba280bf29b402f429b9506292c41a89ba853329cc053845b02190a4e53b876b164a1da2148c76f0e021d1213ac817138e2122134c11114e509566c98d95044b20dc1a68a7a843b35d40008d7683e707cc53b402b94e604340158112842b2f6c5ee80958d22025453e421198be0764630418598fa31fc0c1c1830e2606145414183830629da106cc6d15a231ba105cc99193606be0d781b914ea1ca453b413d991607a464641059896312460e8ac9183d002e0058c451869002e13a810504de301c1108bf904d22fa41328bd9027a08341088215043a082c0058f371e6a2da2005c00b16ed082e1058b84843b08945c74215843a2e72108c215175908361068bbc827b09545e5410584de088409d826504ce306460d8c09180a2fd45fb8beb17ca2f4c5e28105043608445d28ba717422e5409e8b92820b2ed45d7810514e509d61378221027630bc6188c1d183e09cc60a8c0517ee2f8c5ed8ab317b909ce60f8c1d15863022138c271172207445c9427184222e52137cbfb03b62ff2110c13b04d22f9a09dc26f04e2088410d8211176e2ee45d88ba5174e2e845ca813b172509c61338bc684df09945ea426984d2099c12a8bc884d309945eb4267977e000c5e04265979a074c5e74255841a08845dd420d842a08345d54215843a08545cd421d844a08745c64225844a095479a8f3316cd09560058b74844b082c5c14221841a086c5d4420d842a08345cc4215843a08545c5421d843a08847998f3116c908860058b72843b082c5c0421b841a08445cb420d842a08345c44215842a086c7988f2f16c5086e0058b70842b082c5bf4211841a2e1c10882151e5a3cac5af421580162db2108c20b16f5083610682111e5e3cb45b0421180162dba106cb7d041729b45bc400b94d22daa004c009163a002a0fec0091636002a0fac0091632002a0f7c009162e002a0f6c009161a002a003c00915ee002a002c0051546001a0f4c0051542001a0edc005153e001a001c005153a001a000c0011536000a0ecc0011532000a0e9c001152e000a0e8c001152a000a0e7ca6f14d62a3a0e6ca6d14d22a320e2ca6b14de2a2a0e1ca6914da2a220deca53001506ce4b7800a834b211c003419b908a001a0ccc843000d065e4208006832b20fc00341939076001a0c8c839000d063e4018002831b2004001418b8ffe000a0c4c71f000d061e38e800682fb1c6c00341618e2a001a0acc6ef0005054e352800682a31a8c003414f8d42001a0a6c69f000d052e3418002829319fc00141478cf6001a0a2c679000d050e33b8006828319cc003413f8c9a000a09ec64b000504ee32480028273001c3238004826f001c3228004826b001c3218004825b001c32080048257001c31f80048217001c31e80048213000c31d80008207000c31c800081f7000c31b800081ef000c31a800081d3000c319800081cf000c318800081cb17ec00440e386ce0012070c3650009031e1b08004817b0d7400240bb86b6001205cc359000902de1ab8004816b0c7c00040b386360002058c319000102be18a8000815b0c4c00040ab8622000204cc1990009025e0cb800481070654002407d8326001203cc191000901de0c6800480eb062c0024073830e0012038c153000101be0a8800080db053c000406b829a0002034c1490001019e05e800480c702ec00240618172001202ec0b70009015605a8004809f02cc0024047815e0012022c0ad0009010e0558004808301f4000403980f2001201ac077000900ce0388004806301bc002402f80da0012016c06b000900ae0348004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a0230dc99d150118663a18a748c2f1cf453a46158e8a29d2308c73f14e9183e4cf8a808c1b07f452d4399873229ea1c7c38f14f5181e50d8a868bff285454345fd932a2a022ceca1d150d13de50c8a8689e3285c543410f821e29ca086c10d14e50b962ce8a868013002430e42af89e213dc548403f807e197453a426785ca0abc629810518aa29cc61a8c391846099c0698c08855f0abc61a45fb845617e617882c2895338e42548e3a83bb077453a45f78d6a29fa2fac36b06da070a2f8ca77036a05ec0f945e794e60bec028810c8bbf333c3bb8cd0878f0f1c54045dd88fe070a1e8c0090c12187201cc039005e0f42089c11314e5175648d8921152517262e48bb2855f0abc61e43ff87fe3bf22e9c3ff1df5085610a8bde815302a45f74567814e0bec13b455f84ba2b4c13044dd903623ca224c1690132097a214ce39121a38ea20ccd5b05ea35621d5cd2d1a12344216acde7114a37a2163c56714f627d42af8a82854b0d2c2714273830213820fdc1fb14ed09be2f6827684d306b416582be84931944436422185a20ae2108c24b0492070a106c419150d06160d682b882df1bec37f8a7505b600ec0ee416d8892243453e413d89ba2a0a09dc16d02de29d208bca7304d22ae408b40f9885a10a454840d59bce0eac6f4400b841a174c09e818504ca31ec10882c7054a002c09d822104de316c62e827301f230246258c4917b62f7406a86cd14e103e65f18bf705aa30246248beb01f229ca16acc0517e6300c60b8c2b186a3102152c2a518220b540828c26858f0b5408282c71856310c0058c5c8ba7082c652420d997232dc2e98ca7041a32a22e9c26518ee0c0c18582e78416328a132c2e70ba60abc6218265058e30b22e9cc59055e30f461a42af84ca30a4613827304cf086c606426584360a94609421b855e174c2ea826504ce172410d45d5842a2f822e9c0a917e117265398baf00b22ec2003cd67000e35a22e3cda1000a368a2e0ca7f1b5e0dbc6d845bd94e639ac2308e688b7316e45408ecf13ca3b322dccecd099e3b3a1ffc3ff1df215c477b43ff95020ffc77c85811ded0ffe1ff8a868b673c640fe8f1a85933c840048f22858f0a9460b82c9015208845fa42a5858e16cc10a82a48b6702a45f9421597b60854538809317b909566ca825515060d3c6c940a997d602a45f645af9892312c37286e3039d16b6044807e8b53195c4a283f88b43076c0e64599928a195c428886c8b2b0d141b583208b272a1c45f856a8b231a243d645039d62140c759458f9502266c5a3899c8b1b162c3d883dc845308a4548458b8f6a1ee41a645098bda14242c4c4fb013e0732284c1790a1116165438a1516aa286a2c0c5b90aff15c4540457d8b422a1a05cc41b017210822bbc74114e915d6029838e8ae7230c53f4571946216f4543456f845a08bc0e1456b945a25d450e4569956a097a2a6c28702ca09822a4c5c30516097229fc17f04ed14ce117807e80b3016c02c8a768a632a042a3847d097114be27584ed039914b606480cb0385149e24a84930385148e2a1854b1521147e45788b5039d146e53e881b127a22fc516851686df2a1442c836f14f5145e4758a7c8a2716d423d85a68a1f265c5404509850e09fa27dc27704fa01d427cc289039913d604880ec89e727cc26544ef9d62272c75944d5923e24940e744d3926e29fa268c25b155e097a267c549150913360b383d289971d8453b44c9950a14ec5808534898f2a042768167097d1316541834309d6138c56b84dc8987254c4ad8a9280b7016c3368a7a896b0d0c21d841c87f717941fd44b38d8e29fa1c8c8d5072112be42881c4895b3bfc2f98f0089571abc53f43ff9dee3be41ff8a3514f912a648c8913039d129e53b835d0ad2128e56a81f88943335467544139a3a0a3468f4115822a29ca018c413006200940138464893f2a14243855b08d112764798a7c893720d44f983ca886711d421944998d5e29fa0a8ca750ede1c8c37a8742829b29c40a8814d0da1125e35a8a7e88e31424548446f8e5611b637d86f288d72a142998b110a6d11a62998a8488cf3b840f78ee288cb29cc178811688bb11ec2d244319c7210c471d44559d623acc4e889d3039d114e17d811688a3045c5394447875e1682088ca73156e0442222ce0b1c41110e73a81ed1ced10f6781843c882700942098031004e29cc55b8110887f2c1c2d1441788f616720c7ca83105a063c20b41f583ea3c3221ec1f51e150fce1f98a7c88731c8c3888368886b291c5208a92886716d42d244198b4a2bb42cd441793822a0a20aca750e9a1d543a042bb85762bac15b432b8656207c540417d94ea1d040be873e832f053c0cb81ce88272ae453944118b7608c42d04197832e0664435440d88f62a021fac78d0de50fce1f98af907e9065e0a7819688131c943f587710ed1101e3b88775152510060f78400880b3ac42778eb28803150427385510af10ffe77b85cd1df10ff644c8b25112d0fee11885a687f321b45a6886a83eb3c1c0fa8f0887d71e643cb81c487cf22844ef886e87c729fc426839287c3090c15b43df8ec22cf43b143dd913e22845494225844a2a0a1edc7e906c10f6653a83d50df21c040e281cf10a2202c43643d594ea1cfc59e873c87a712f457c84be832f065c0e743d1830215740ff43cb94f6)) (q (ReplayFast.packedGroup 6 0x804102835e8db305ec31246d78922123c0e146d5840208140e646d38b6a169a2e6c0a5010a19322b8c5710b9a2a02368c44f129a29f2367c97d12fe0712366c97d105618f2365ce451c8e10c47168e0f1c311b1653e893d0a2d175e54184e90bae138a361ca7101ea2ac4077467f950617b40bf84d88ceb023407846739d223a8a184ce851cc20c22338ce3d1c9d0a7614e8e2e8cdf3854717466d9c2a38a2335cded1c0519a66e08dd6883337046ee430d861a10622e4cd231a71171e6918d3e860b0c1468645c199f234322dcccf91a250bb61768cea8417082c66345b3995a331a237c20b19810b7e6568cc0853b0a7433a8e16853b09543398e0484ab001c2e38dee800f001c2e08dd8800f095414e82df000e362a12ac2551b850a76233829d0ce23542233c37b0cde34ea1bdc3790cda34921bcc3050cd6343a182c3050cd233ea182c2ed0b9233b2176c2d7060a335a03dc01b003a000c5398331009a04541bc807a85af082c1768cc284170b5c1058cae83a70dec542407f83a60324043824100fd0fd6398897903b21c4437e83f4860307644bf879708dd019618080648437086c33f4215843630e410a85b918a10b5e10d82d70b6630ea1ffc46707fd19ee233867a8cef19dc33d46c19d5e3afa35fcead1d7d1af67578ebc8d773ab475e46b79d163a72355ce8b1d351aa672c83108d4f38dc72546a59c6a392a351ce371c911a8671a8e488d3f382c711469d9bc637e234dcde51bf11a666f28dfa8d2f0c1c6e6421d9a8a087234acd4704391a4e68c8d2e8d23346c698468399e63412005c00b19c51a060058ce08cff30e416b421b8cfe086c607467f98163092164cf1105910c2e78782c886073c4478a42e79e1e3c52132c265199509c61328cc8801709940058ccc84cf09c465842658cfe0b9c185830304ce099463c467f84e232d233ec27119650b2678982c883eb3c140fa43ff9dea0ffa33dcef307fd174e77885d28cf33bbc2e944679d96119a33bcec908cd1236763848c8b7b3b1424643139d860c4a188ce6706210c3e732830e8887398c22185bd1cdd110e2218e7a8ceb3804339cdeb0b8f37542e0c2551b7d0c1e6c8830685ff363c17f42fd9b1a0bf220ccd8905bd095600384190b82361c12a8d968b83171c6d244198b8236ca10ecd5704390ab66aa82ac8543354c150430d9a9e0a72003c671061a001c6a684191ab9001e0038d6a8ce334dc337cd210cdb342c335ccf70cd333a42e4ccd3060b32fc176c20b19550b5e6278214841716e4105830505da31c462682d68417082c64e45b9986e16ce6058c2081532e840544315973e02a2164c315059216cc78f42c985923c9a18ac3150b7216cc78e45b985923c92233c4671dbe16e476a446788ce3ba2246c48d1dba16e4769448d88ce3b9a189c3131db616e4768431388ce3b92188c3110b7a39ca188c4431cfd0c3e18785bd1ce10c3e2218e7c86130c242de8e6c8613110c73c4307860e0c2412a8d9e8613171c6d643078b8236ea17fc2ff060e09546ce43078b8e36aa17fc5c11b710bf617e82ff04aa366a17fc5c71b510bf62e08db685bf0b7c17e82551b310bf62e38da685bf17046da421d843a0b7c20c8d6485bf001c6b942ad86260ab420c8d62855b001c6b842a186220a8420c8d608543001c6b7429d861e0a7420c8d5e853b001c6b6427184e20c241338c7505fd09c61058ca0842b085418382fd05be31ca10ac20b193d02a615680a9042a0a84138829d0b9112062468a83090225ec54046679dae0b1c76c466192fe1bf43c9861e88c3118453944a793e6129a18fca870bc20c7a32fca870bca0c7a299c1d3014214ca0aac1d9036a05ec0aa465d859605ac12f4659800221544168808844306b4110459583a6021403f42a595061784152456980021652279c1d30182028403f405b80a229dc029805b09e629ea0b2c28702ca15a42a6445d950e16d422e446d83b211b2327c1d3014a01fa326c1d30a65133654084ed099915ae2b58a868937074c04383b100fd0f6e24d8a7a877b1f741ed4291852229d2192ca87077a0c92325c2cd06c109d600282748c932a1c517897d142d0cd60ec83348c8f108457f84228b5b033c0e980a3076208dc2d64645884a2ae420f45a585722b7c15e459f950e1694579859e8223044408a43d387a62a0221cc98308710ff61fe8a7a8813102453b40bf83b602fa2d1c5a3150d166e2cd8a868c87169454344d989b22a0a320c76714ed18fe3a38a7487df0fbc53e463d8002202231dc999150118e64e28a828c6f26fc541463593762a0a319c9c31505184e4478a7a83fb07f430940f181e229c2318c6d114e118be4768a7c86b7256c1ad432180020c82316c8ef14f907b60f689728c57226453d4629912e29ea313c93714fd12e625c8a808c4b07640aa43ed87da29f21f8c3f114f90fde1fb8a7c8c4707a4390457983a601fa075c0eb14e103d607a8a7081db03b453840ef81de29c2079c0f314e100de0e8803683f307e453b44c189822a0225bc4b7150112f625e8a80897712ec54044bf897e2a02271c4e3150513862708a8289bf137c54141ef83de15e20f2c1e514e9077e0ef8a748c43000c03d41e183c229d20f1c1e314e914ee29d8a848a6b14d454245398a722a1229bc5371509187e0ec86f28a7b14f4542461d9336) (q (ReplayFast.packedGroup 6 0x21c6428863c90d301a40aa486585f607ca42ec7250c29216e4ba8a4b143d1de635a877914e121660b981a90c4906663648390828f21d40a38199039d089e539811b013a044a10fcccf19a2087c11381cc909f116c053841a9093040407e864680f3096403c825c8f7f047c0908a908937029424d4417950e16d420b47018c1613c2370c061009e095a11dca8704761254370852684772a1c2dd85a30c8608ec18b46e1862e1b82227c44f14fe213426943cb8b6e1c021b1ca7b14ee27cc1b187bf07951aa653e86a907d91d8653e8091104a172c354cb0507dd19f62dd83ee8ccf251c23086268cb707a40e743158ec21aa2184c6670ec20c22189c3150625110e3b0844286f7196c33e430d8e8e0c3217ec74705f902a632d80a906f634fa17fc74705fd1a5e3a3869684e3196c13842678cb6099a105c0a90cb6082a132c65b04c9001e32d87470152001a182c65b01520c121bcc65b01520de212ac0a90cb61d1c12a8e0288df02a432d846e88cf196c0548466908f02a432d837b1a710bb632d80a905d90b5e32d80a905ad041632d80a902091a0e0058682853b196c3a380a9053919de18a867687ff0c541ff467b862a19ea246c315091916f618a85bc8d6f199c35b46ab8cce1aaa187c761061d0c463b08e5b062121163338e869087199c74446ad8d5a1ac40e2481d929e1832195c81d065629f2420ca71023a00f407a483f82fe189241ec2f10c9520ee0ee803303c520be0c0827e8a2f29f40e2882f101e145a41cc1bf0382070a41bc53915c614f23ddc4131a551ede3dd87b7039d0d3e53a82d1035a0772112c34f044920ce0798aa501e118be41687688c5b18bc5a1862c905f231446381c4904f29d431f8b370aed1f464a087d0904b29f404885cb07d9169616685a4843729f470884310435208e2f6818104f1208609d870704c1207e75c8ebb09de3a84752480d8fca1842405c2f1018a0af2404c0a90cb60b5c25082ed0bbe32f2403c0910126145a402ca7101de2abc0794803830207ea3d5c5cb0f5520066ed87ff9b7a37123fec6670ec23a3c5408dd31b8e376c6fb8e091c3a38c47228e55061e3a2474b87f91d263a1c2218e511c8238b470c8e070ff737cc6de86688ff30c5475587ad0d8219ec2de87f583ea19e421e87f68f4b212c42781c489ff272c27f8a828d031f740488a708017196c34087a519761d8c3fa800a8f4b09c400547638f3e329a333ca851d021204741465b98da04ec63743158cce2a12054c0a90f4a29c432d83148e8f1d1c3b18a7c8ec3397c72e876112a229c23fbcf1705911fd61338264819729c406582d1007603b23f9c5df19511fc6541834b079f156c26c43c394ea00ec2a3816b03b901261e783c301d900c60248031006d10ce54385e108651fb64ed89d9039d1fae225844d15211f9e1a1842b0c891f8e625812318911f86408850e8fab014c3e9c03b006d1f4634785168f9706dc17b82ba8f8b27943e247c794ea278c38383d48f8b133c54047c1864e1f020cac86f032a21b23e0c34706410f7e1ef8a768f7f20b40e243958a5e0e523deca85035a151c29a47b985ee29ca3a4c34d0e92073a04bc09703991ed61d081cc8e03178c2d3429194ea1dbc3808291164218fa3d9c08709e51ec62a08a908e9b0bbc3a647af8ede073a3d6ceb91d76101474f8ea48f5702443be4217999e085c66847a9950605dc27683948f4f17140fe421b9c3208567168e40820b086c08282148f4b0c5401f80a88f4737146ed47a1999e1e24668479f999e0824668479d9c72110471d479b94ea073436a803d03c91e1e2f6834b08362c2c21347859d263a923c1ca73014e04323bfc08b0a5d1df60b582588ef716dc2d34779823a29ca26ace3909aa38ea3b5c16b097d053e24e814f0a2d1da6407863c85d30ba417c84e88ecf08fc12081c2846f08d411b81c28ecb026c05f47639b060cac6c247619cba1b4472f47479b0620746c244e989d21d1a3adc61f03891d667188e44810302042bc475585ee1d360db82b68e97156c29e43e185e20f823a4c81710e1051630881450c2905b60b681cc8e8f139c54845578aae2a0a3a2c2f114e51d0e391872703891d0667e8d108e7f217c1fe455789ce155c27041878a1e061c307473d9036051e436814710e91ce654281ad0e6f2a142a384c88e6b2a1c11c87338b760b92397ca7d103628f428b45cf8b9e2a12394c65713c621b22e7c1b70aca11a22bfc5cf0afd18d62b38709030618d2384c5ed0302159a346ca7d0d1a1c2237fca810de21bfa390c27b15aa09f238fc5e10bde17fa2b8c5b50ae1079653a81df159e07922c0ca2d150e1604118857c8e3b0a1c0ba84a28e371ccc39881c48e3306a40e14717901a208431e471585de0b0a389c72d0e560712386c47908ee070a385c289013e09ea343ca7d0d0e28f4384446d8e5611b2384ca7d10361b1237fca810c1e186c40b8705039d1bde4bb897903891bd6408863c8dd325dc37446f38bca17cc2ff456f838615bc0aa46f1938e27240e746ef890211cc2438a81145e13c2376c5830ae1025604a8a70894709fc55e828083ef29dc25181f68dd716ec2b8c57109e11ba640986588bbb11f42ee44f594e20b6c27a46e786920c82219c433150d1b8654385bb047a15f2208c411150d1b7e123824503851b7619383208db7) (ReplayFast.packedGroup 6 0x26fe0af84b8937b0164029831885431d1c150430d8e8e0c32156c74705591a563a38694843b1d1c10e40078e8e001a12ac74704a912de54085cb02d612dc58784b88f6f2d042ce453f847e14fa386ca810386057c386465b8cb60732386ca810e1a14bc1e945b18f6e128a190c3ad06760c822d5c5ab0b6201724ddca8306960a9403b84d883fb16c40fe49b9863a0e1a4dbca73014e06aa4d9ca71007a1b0a461c3b3118629f24d7ca85090e14e24d6ca8508e6151c29c44e5830213922f7c5e10bde181a4d5c2cb0e290d9654388bf06c9267e0b582cb046e022412c4985950e232c2ff40a3847a0eec051859489db2a040b484ed097d1e2e2e5825889ff15fc517825889fb13f427f81cc899f133c4c284b909031204542431b94ee198c18d4615999e1e2c66841898826349a0a2c145031218524ceca7f127a213426946739d6a3adc2778e8f0ce51ed66f38de901aa1ed24cdca2d10b52666542874b15ba127a4cbca7f0f2e22aa31fc63f164218524cac711072d263e3648a7e931b0bc413e807504ed262e03b84e284bf0a1c12f481f8116207a4c3c2f104ed0f3e1e78a8292f7018413e48af95060604457428b85160a145484795813624323c9c7930f2a071228fcde70a3e37a24b9ca830ada0d9a4b8ca8712b217fa4b7ca7705de06dc1b947479a960b746a442658e8e09944b68cc484cb099466e496d999e334465e8ae7197525ae6ff8dfd076615cc53e49698d9e1d6a2feca810e0e206c0acc5fd16b2143a0a5c14b02b207122bdc57f0af6181a4b3c22d091620fa4b2c09105b609644b1cae904ad0d9e54185e306cd1cce54383170e651d2e243874a818706c4061463b950218ec5a2861a80bb081c1018a90809f073427c808f0087013c02e8043017d1c56115871492c3390472184291c4a19b24afca750ede1c0c30a405980b229ca4aec09104b125661d98a7d12af22fc53f472990221ca24a8cd1d053e347a48ec2b9158a0afa47bca870b6e0b92348c6911a123452470c60b0a4e166a467c2b711ca23da44cca81145e143a421c2cd0d6f08e416146ab8486202a188c3110d6d0bf618886aa85430a8417e427184e233723a3c26519bd1ade42186b68887210c74c4307888638f472942ff85fe1d1c1838dce90ff0bfc6e5484585fe3722221c44310890c3e72b830e8fd3034c53942e181a629ca16ec2dd14ea0b843f48a7090d3034c5394859825624723b2c0210ec91f562fa81c30bba2382083c8bf113103fe0ab885880db01b44344025820e009407f86c28187030c3ea462f909618ba366c8cf0d991b765438a2d12ea285a326c3b1014a0224326447788ee0d2436e42739506178c13941a180a206822b4c8d310fd11f623e83ad064e15a2316c62d14f920de41b8a8489b72a0c05b80e109b522f63c686f90e56187a374c8bd0dd116ce1bd85b2929f0eb421346758cea29c2380c70115092536539809b022524ee525859c926f29cc08a8ac5021d24ce51984f6925f122424581c2925b1e44278492b8ca621ca494ca2d150d249e0d68a7492473954187491d923a2a02490c2cf058a2a4248ec6f10e0a18ea48dc6fd0c3d0c6e3b9864081e70bc418d40eb81e62b040754483890612140e14919819e03440e1491790361ca248aca7302262aa408a4315862a1aaa0d0c0c303421f4a489c4ef1505244616b82ed09421e7c65d490f885229f2486ca7302262aac22840438086011c12e49099c8224164228e5108850866667821919a1017602e806704b9013e027806104b91ebe3b987ae831306240e7481f8042007c00c84f90ec904a66258c49025229ca3fbca811d1a3a4c75586c10cee07d43fb843d0cf2207c2de4903880a115454143a99bce0ea46f443a59bd2379c1d288ff85aa29ea338cde7160637a21d4c8a5075229ea184c671061123ee46183af14f912be42984ae8b473a3c74942e5950e0b9458485a28dc7048c3718a7091ef1ae453841ab94e60bc408941a7834e06ac0e14833906629c202ac25900aa097a406ca750cae2032131c5cb0122098a477c8ef14fd1ae635c8a7e91e729fc597839291e300f410281e691df2cbc31347d194661f423b2c3310ec913e614384f891db16ec2d348eb89b202ec27048e995021c0c28748cd919223340e242af823e048415783308f6315143d848e7875e179428948e5857e2b0415b48e384561522470c345075a1b7246fca4b0ad52376178828b0bb2029c13e403781a200da373c4890dcd236e230802a8a7f17b429f48d9819e2342238ceb11d66140c23848d794ea0b440ef48d1814615e2463c0c10186070a45cce451d723954754830f116b210c74b48b3869619123edc7db13c21832458c0910a3522be541855d09b122b6541855d09c113f627e89cb150522ae36486c7038922a653e832907ed1b1604880930d89229e0868abf021d227e112864491370cfc0e643f794fa0fdc55883f0912f0ca40e64639912e2a0231bca830c722cec31b4111809a044204aca81145a25d444b40938126025244cc7911466287a44bc63b166e183a44ac00308760732449c04d022920c6418863c912328bc50f488f92aa0f6a43fc97d10fd223613f8ab704f507e653b81f9155207ea445c6b514fd22260ae888185b6096243fc8510de90a6e4f9829a8fc32a040e286cf0fc121f60e283511062)))) (q (q (ReplayFast.packedGroup 6 0x28d2382c7050c451a5600a800d133d0bfe34a82fe843b087417f46978d2a1a5a181c21d0d2d07d60fa830285cf07d4173469f93de1a7a4ffc9ef1c3d27d64f78e1c84e309c44fa426584ca27d2156cd43055927c666d89f0890708c424148e191c22a1a4e3c977138d211e4238a7493d7288453e48af8d6629c242cc2e113fd1d9612189ea8e9722bc541445988b22a1a20bc417150d10462088a86888f111c54346ed8e962a122c6c13510b1162e00f8764890b1204376437186de0dc223bc4850b150c862c68a7c834b069454040a38182028a07fc323064101be24580fe80db01bc03642d9875a11da0a5c2d9043504fe09f814a8b9300f408e820500961882186c5c906190446539811d022108f611e808504b114ce04485329357067c4d547478e8e0c32283c5070a0a073254dc08f017d29465288eb09533349c2e34125824a29ca0c4cd0903110a861f5899a815302a41504a978d5e1acc0e242bf859608e415f4a958e221982547c7bf0d851df62db877c951b12842dc45c9860a104c2e44a8b85620acc13b4215842a0c3a0f0c1e3154a07824fccdf313f12a26625812f1891254e54084c1159e12ea44eca7f1272254c313481585ee0b0a099c815113a21ca098cc49026204ca537c1e90f69297e52f8a7291a329bc18645a1810e234222aceb11d661154286850b0b4128de2d78a0e914f229c5394a19943229ca0d3c1a70571162e0ce858a914f029c17d88a684073aa43fc86c11d263a3c2778a3683bf080c0ef4a7988863aa2537ca4d0b9129b66ed8a6094d729cc534c2f106c1299e2098d26940b281453949ed93da2a1a532cd410559196e220865a94c733644f84a619be227e252fc2fb053129764558a7e94b70b7c2504a5988c2134a1b7c36f14fd295e3578a7e94ab3864716483d818a20f2529cae904f129464028eb284b7096c566825c949f128467f4a4d8942170213dc07704f5174e71c8e3b0f3a196a21ec5d30879120e2f284829493371c6ed465b924a196a523ce2d148b37c44fc8e188743379c1d08de88ff71fec4fc4a43800a16ba520cea51c323a4c7168908947f34f41504a3b814e263251bceb9146b16f43f64a31950e1e4c1b2413382662a42513c0a70bcd120e241877a88cf119c1864a2584622792402c50b0a1a07323bfc80514e200f43bf88329443206c516814e94373ac427e8eb2908f1dbc381861885b3386c7168961108e39020efc2d903bd1b6604e89148b17091436c43578b160d5a50cc0a7114d285e18e877a942b031416685fa94230cc44864a0f9b7a001a175c2eb150119ae334866a941720644d04a09914e29ca503c6fb07a91676520859c897b12f45404a058f7e045a501c6a1062927fe35a83e114e51fce65d8a7708de1fca246c48d0fd91636347858c93fb1e740e689fb9c7210ec71d499b9176266a3f9c4a10fe6034a3fdcdd31b8e376c3fd48959c7238ec3ce889509a9271e409882d0c7915ae2f985e50ad505760ae8966853f347414f8d1e92d7076c0e744379c7210dc71d49118276078a423c4311c1d19ce5418e9f1d4a19ca33cc67908791fde2bf8a2d0971017e02c805e81a7271c0698910895b12b43fb47f9895a1fe23fec4ad12d61ff2404c9c701a62022335c96b0cd502a606989c701511a7e4b5869e888b25ac222420b81a6082a182c0d3138e0c121bcc0d3138e0de2237c0d308dd119e06989c708cd1d1e06989c7108d0bb606989c705d90b5e06982d6820b034c08244a1938e1282341c9c70d05002e4e3800b19e6341a14ec96b138e034c3a3829c83eb12b40fa443d895a10f24fcc96b1c0d27d64e38cf093e3271c67749ef92d63822397c57f0b6e13c22c6c94b0e5d0d5e2c6835707b91fd60af862485d705ac2db84b8824b0bac092894c84ab05c43124007938e25ac06980070cd615c412a47ed895a19ec3fa44fd89fa076c3f649dd89fe25c6516809114f922be2f688ae8b8f171c150492d950e28bc496493382c61e2a22cc4f716b625c2004c459001105ce40d89dc82af05cc0ab86248ce32a1c45f89328ae337443388dd28757345c1d542a38b6a2a1c2bf857116ba13da14fc2a3053e07324f6c23911ed1b660af86d8938f33941198ce68f77342468a87ba897b130456984bc90af22d4754471990aa215c0e243f186be0fc231cc2f112320af20d8c1b10e3110962e4830c80ff02941d8807e88472a044e386388337108c55e8424832306440cd8636852b347414a8d1e93d70bc40d682d1018a182c16141a588f616dc3b541938326069431b49e981a629cc61a87e305ad27962f2856682ab058c0aa45cf909a0dbc2e78a7a850313e414049df93be034e60480d314e5062667f8d110311111e2f28446930f029c4c34643908a377a20bc5b508f6105c578864290e32324438476b9502151c3b544118bca0ebc2dd8387162a10423c7c78d0f1e07124f0c47b11ed277e0828c3493bb29f449e849c93b72a042e5854702d6267c2ee84be923f06dc38a4185859608e40c2465b8876247c32d437795020734194837693b329c408e89b293af0d2c2f6884e93ab10bc04e8646939f029c4e149cd8542349c69e49cb875a070a041c0830399271603782769387106c582841c86c30b2c1b047b78f6e17fa4e0c21b120924de1af87e7084202740e64035806a24da3e8c7d114f9) (q (ReplayFast.packedGroup 6 0x14f237fca8112ea28bc37f47f392ea24ea038c071138907ee3f98a5a810707ec0168082965320e423447d98fb22a1a56cc2dd0fba0af24c4ca810b962a0419385308c672a0c3888ae1131218ca246ceb51dd6123226fca8309c62b6426f4b278652254a0b6ce3b0f3a05b230cc7af0c312c963c88a2f0c0d025e41d809695ef2a04046852f0979236609d8964839329d437c880c838f07240e380ec8683046c33a41f386822a0a016c1fb005a07ca2a6c2330f221532043c08711b1237e56786e914f51fe63678a868b4728b457b44f3810e13ca250ceeb0942110c46f85a30ff10d061a089728d4f38cc35383150d7619dc0fa86790b7a3ae475488b512462c8e2188e44964315fc2dd860682cb08ac1658164963f005c008831d0bca106a58ec98d0399296e65d8a7714ea329c2ef8a5a9317262c26c45518aa215643df495d859a16ec11c895c95bf08e42dd807890632044418441f844a20d420f411394e6048422b811295b70cc41578ada911b2a0c56f81cc80e713e40e684d100e6223258dc79706692c660c48a3e828f29f449e8a81145a278c0b989eb028d2af6048837e90572a0c0e6852f15791cfe567899d14f518f653f884d12aa0f8c415873f0c792c5e721890496230b743408258913f227c31e48918f222242587c8bf14fa0ca45334b0d94e6231c0e18051022d0e761ce828a9617024444489be96130b6c4ae4b0783020bec1414b058d921b1c32c48998e0e226232cc351038a0e4432c49c9811a20ca43ec8cb10f926fe2fa89c88fa329f445f87d090b72a042a385a1937e2a0208aca73023604522c5c8c7034216840e14297945e216a147c58b051e0a5c548471b8f22071436786fd0e35216e465885a96071ad41708a7105b601e442081cc8aab15540f74ae18e221c6a298ca8102d614c2427cae1150d17c653b856500ae17c236bc5e5109d167e1d785e10dae055c49b454f889a153a031ca870bc21b5c2cf404580c601142104b01830609da57fc01f003202741af842095fb0eb41a48644817f10bc04e811b017d06264ef837b198a298c0c441df83be29d257dca83069212243a547ed8b7a1fb257bca87117e13c257aca750e4a0a4254eca9d14fd06a64a581a89257228c49546d994e6046c36c47479a121d1a0f0c1e114e92ac6042888092930ca436a46f594e630d43f1846e8ddb2a14239855d0a751a1e6de8ab08af3121c542427986de21343768a7a843f29f44608686842f20b437a4089811215e204ccccf19a2087c53a85df14ee085c4a44077813201dc13c4af382ea159a578c5f3014e02e24c2ca8714962612533c95908560fda3d3c35f07ed0f0e53a82db0785153e2a787a690ab1ad453f480b859a08ac40546c18c4e215445544a19d421b04541437993be0dec6628a6305be12845338cf506f2104c2e34aed90722852575c655104d17f62fe8a8095cf278c4364ae18bc60e1a56fc52f15b70d042714ad794e2252c32b863095a72a1c5168ad284df06041374ad5850e010a440c16b11012b4e36784f0953b22dc54e481992ea2a0a211ca811032108a019c03303fd2b4622286a0959f2aec4458a70954f068c36a81fe9393030c0e147df8df612ba306c7df0c19163e3d08615039d0e8654087031392163a06aca61154e0e8406a829f084917c617d85f0861725dc1854acd873e07ba474c7730c3105860b08618828f206c516886d028e194436788e8922f252c48b45fd947a17f2565ca870f220d922feca8113c617f2004c5eb00112b265438791158f28cc3ec4ac58be61622021c4f9008607320aac22d02a92b0e4a5865707f10f1e54089e30df625fc1e348ad950606044564949841e0732306c9490c19237e54388bb11bd1836514860c8493214c124437385f60dca0dac1bb03692b063e2853893772a0c2f089ba957729cc02b82fb15752afe76085bc957b05dc45640438116010a55cc5e3030209da417c5e3105d26e62f289b8956f182c0628ab68f2b29cc08d8794850f0a1c55c4abb94e6116c50c41b5836a070a55cc16909a12ade0db82f71085253606384f88c5f260431747d989ee2d74278432f947a1bf448d868f0fb2060c197827e8a0f29cc08d894c855b349c156412f9896312409781290a0e04c2551c84515452ace4ef8ab2858f0b1c54249e994e2307c4f4434f82760d3a3cdc01b003200743cd4ab59bea1a7a559c5b314c5255e3058957150d21b640d886c90ef206c43b449d893a29ea558ca7b1ba20b543354aaf8f6a076c28f42c994ea151c0b5834e83eb07d41644115813a0452556c5e5063a169a331c85914fd12761a68662826304c462540a99a1202a20a7c14f028e1272187ce41061d29be11c8815818a2052485c87f1bbd23d6537851e89e7091c27946638cc60c620fec2e303f91d6e1fa81c48e371c6c3ad41a98d16242c47a415d83520572554c5bb075e0fea553cdc71b7a27ba15fc1ad030a2b1415f42e58afe28b4172430b902620c2173c2e706152056168819f10292a9608282de9547377c550cdf513e92a7e2dd809104b92a7654e8a7e84f736f44f740e381c613e413d81cc81c7038c19f841c953b25544ce4a6799ea33f42dc8a66946b38cc7224a21814e2452111cccf044633424f7c41914c227e416a8dd30cd1267e67a837908261092360c443095a3aa42028eb90d82) (ReplayFast.packedGroup 6 0x274040402994e20dbc19881cd0d8627540148667041b070c0ec839082af0ca41df8802819729c4065883302361c32032c4cd06be036c1f68667044d012602483cd005216840e1405f899a2a045388a7315f20ca406d8331013a1b0c08b890d0052017c1b8806506e902d61d9805d14fe1ad45398a7114ee0b4436486c704c21f340d6820d0d9e131405a81ad076613140ab860b1391055e5398a7f0d6a29c4168886900521b0c08d805d14ee1b1c36487cd041a1314367836f09820acc295815711861c7c380892d0afe25c458180cb0686199c27f41578d6a29c424d83310bda1f9a05ac157000202d405683ad0a76182c15882b30b860fc4517871b0bde14121f8c09107e215fc2f787e70a11055e53985ad038606b43e68a7314fe1ad453886c70d920834367826103b2122c0cc88ab0e3e08dc2b4815707ba08941af84e109e114160c1898687e301e41f844ff814e270a270c3af0c8913162928a7f14e61ad453884c1835a2852106ca870c16121c2f083af0419128e0488ade89371b2436386cf0f9e0bc405385ed02f2059403b84e1125a2a541c843b394e606b453f86b514e2146450a435d8bc20ebc3f343558d921b1c36786b514e21f342d6823703860f740ec81990cce167c2784281875e13c2130c86904c229c416889b30ef229fa130c6b514fd07ae54388c515a5079e3678a2f1439036e26680da83c72a0c239855d0f5229cc262882b066203ee025811681bf278c44c40bd88be0f4202ec22b00ba29cc3848a8280730814025811d007a00e4310405d94fe017430586b514e629bc538405d80ba29fa03ac5f312ee2bfc58e406d838617743fa405d80ba1ad45398a710456205202eca870f9a21a415386030c120ac41598a7f0d8e1b2435a8a7314e201742a185470a2a146454081a10b8629f44ec806d0f9a1b1c54386c906a229cc35a88690f9e060c03a891b140901d60c185c314fa27645388a8706a202442d680bd0722076407d81c309fe098407f835500ea2b1205eca71150e0d443758b0911ba0754547406d90be230c1c8808703b2070c07f828080bb29fc3e686c7150e1b241a886b514e229cc15982b10c12180c15388690f921f3c0d680bd01be29fc3638a870d920d445658a7d0d6a29c453988690306244408b811b0242078c36a805d0db601b41d983910cc22a042df88a880db29f454383510fb224b42bf8a8100da126c19488a90a0a0eb426081c30a5606820f1ca7f0d8e2a1c3648351159629f448881830d6a29c430f819911562aec50c8a7b08c20d745828719105a18ac36040df81be1ad453886c70d920d4453987cd10d21f3c0d685830b5a2a040f18199115612bc3758001042e2c2c53d40df94fa22fc5698585150217cc38e816b014e2aec4788a7b0b12037c540816b0a8e182c2958a870fb215fc49d87f681bf06b41b081830456151c0b58a8705962674230810d035601644d6818103d62a0c1a88ac90e5e220406f81e6817b29c4543835114e629fc304860310be255c53e89d914e6128c4c388dd014e0a1427c85f30af6044c533805d1522031c05e85548503029c1404a05833224b22e1ca87117e2b4a0f1c5831502060c07d83011612078c2e181eb040e281242fca8706a217fc2f989868c57217c315491183061b1c54386c906a21ad45388a7310d201440f5861f11560004036849b0385187e30f8369122126b653b84cb058e27cc4d68a829277031c3b54395950611cc1ca484f950e16d423a884e8f4b29cc1788a108ed31e943b4427794a609da44cc89915010e36525893b168217fa1c5c38d07152bc654286b314e2263c4058a7295cb126c3ea438b8716043254dc4311c8120f604f8a9a9017202c571883c944b2a0423a80da93db23bc31382e1128e200a1f7c34b08b6109a06dca81039a14bc59340d781ae036c1f7410f950e11ec30589ec8173060c3888a2514ed011653985e5014e0bec05c810f008a0732570ca750e26184235bc2cb0d6d2b76542855d1393121c29d488f950a122c23441ff85f6015c0ff48099502151c266480394e20cc44e481cc81f7042407d813b02d625a454047ab94ee157440146c58bca1bcc2cbc391150d160e16d87aa82cf29d40b3820103c1143e541834b0cfd07ee4ef81fa81a720240698a7489b30d2c26c4259890211ec24385970b062a045418a2d103629fc45f825914e61d9212cca750bfa278c28786c502760964166474580b21d14086478d911e29ea289c60b0a2518ce074863284e309c4667826504ce32a46538ae519a10cbe3c6832e879703a457042ed84620f2a0c4c2ed0311299e45f8a6694b70bb458c40d581aa29ea360c6c114fd1276095849c937326e4543497794962bc21b9c37314ed085e4bb8216906325dc4184a278fae2c420fec44d03f905ce0b98a7c89231244122883e887f2a1c21f859a943b2a1c3038b5709e11cc650e8a8689e70edc279454f8e622c6a05fc08d017d0b8e171854e8c1b279c306415588fe0552317c8c50c5d030e1b680c282db05b471c493b92762a1a510c01d0032026226cc5ed083902c605880b509b122865138a72911328845394637807e03b225fca830bda131221ac2fb14e50f762bf8a2f12e2222204bc4bf012e078a0dec8a107ba10d431b81bd143d27161a18179066100be1cc802f071d14f6542846915ba))) (q (ReplayFast.packedGroup 6 0x33d4209846685a724fc49c840685a317944c342bf8bc223b213ac5f30bca181a0c9ca7f096619620c8c685095d00b654188290326064413a4029830200b44178ab9008e00a20ddc1bb14e90abe54385e3087d0aae2f88918841308243c48a7480bf0714257805e84db2a1c3cb898484c3183c59c861c84bf0c1420985c684b705ac41d425582d2097a125c5f30af508464a58380841b29d438981e793c61c1c40641d5812224ca0e3c7d70d0224ca04cc1290f42290c04c41bd86a20e320ddc6570c2106ce02a809682b7056c12a418f82c620fa0bcc0a714e505de35881c482e32d14437416f83fa152c542416d8e0e2b820b2c2f7036e031416982c282af182c56e413d82f62792090c9851505045e45f86dc820329dc0dd805106e5036e26680db0042200a07ec3af06be109a065c5e1067102de30582be816b3a7c26b8ea0810f19445734083950e25d4496408194ea195c3e340798afe172c2db8a7d117e1f6203bca850bea11a2032c7a112d60262031c4a9000605b2014c08302ee0732012c0250d9229fa012c063150e00a4541802504c2017453b87cd10d21f3c0d6806514f629fc36386b5119625545398a71089e0b4403b85ed00de1b3c0b28a1d01222854115835309ea200c4ee88e30c06182431e8551055e04ec0e381d50f7e25a40f7818309b501de5388a83035a2a042a38473099a200c010832909d6036c57b83d30b8a16fc41981c70aa214ec26f8609016e10043df406f83ce2a1a036c6cf1259019642a8a7105a2018c5438029150600943e68a73018601941598a7f119601b424486ef090a16b4585406d804a018c54382d114e6030c0328a7f11961b1c15986090c0621a4178879500522a0c2ad82610f9a01b4367892d0bda28740b2857f12e2013c56d825b11d609b4486406d9506156c54088090bda2232032c0291506156c43481ad0bf208fc12087670bea122429e406380c61ad453f406394e21d9453940498f8a1322014c049150e00a43b28a7280bf2334418405b86a22612024c04900521d945394049804a1f34024898514fd01264c08983115629fa014ca710d6a29fa012ca7f0052009454182610f9a21a40d686c70d921ad45398a7100922a042a3805b150e0d4403f8065056601b4364802515061b1c02d8a8706a21f3435a8a7100922a0403282b30b060d6453987cf0f9201741788a77014e151c168826110d2030c01d8a7b0d8627cc1ad811b00c622ac0cc87190d8a2c1441684f105462c04195818f1456201402f852b12a501b60e185dd00da07640b888ab03321b141af82a30b420cac0ab84af113d019635a8a7114e606b450a40638e220cd41b4834e80bf29dc5418a7b13e600ec1a881ad0fa601644de8363066606cc0de84070f02235a02dc6b514e21d945394049809216ec024857f0d8e009454186c90dee1ad45388a730052017453b87cd0f921f3c0d68a8709e216b41c881d90e220cd40e1816f0076016c50a8519006d0126363802515061b2437b805d14ee01241fa805f0d6a29cc3b28a7080bf281454340498d6a29c4539876514e616b435a8a710d8e00a40128a8300ba29dc5438965045604ec585854f14f606644558719042d00a65398a7f0d6a29c400088ab0d921b1c0248001004a2a0c130805d14ee0d7c53f88ab00522622024c0251506098402e8a770f9a262437b83f5079604ec0538965075a2c842f9864505e208ac19d84fa80530fd40b2402584c2017453b87cf005229fc36386c914e6012402f8025002a0004008848906921b9c0e285ed15fa0d7c1eb806305e2029c0b2817900ee2a5409e402580be00a453f86b514e20b44539826110d206b4012835f00ca1f4c01d88490d850196130802506be017c53f86b514e229cc36488690bda1f9c49b88b31006118453d844f00ca29fc130802506be017c53980490bda22cc53d86b510d21f9c4018a71126e11842278935035a182c243821106aa10fa032ca870b5a0832012c06f00be00a453f86b514e20b445398869035a1f4c01d80250d86047c090810101fa191c21685ed00ca0acc4c6406f94e616b40e1823700dd01960d68079162615640324079835a14dc05e852280cb148c29a405f805229fc35a8a7114e6012416886c90d8e1f3443481ad11860ebc1d683b108b22a1c2f986cf125a13c42bf897100ca017c115807880bf29c43e9803b0d86040419880fd00bd019611b83dd0385017e1a189c2809300a453f86b514e20b44539826110d22a042a3847305b2133402f83b102ae2bdc06583c101b6168408d80490385017e4348a810052151c5388a7300ba0b4413087c90f9e06b403282b10566021c02f8329096d017e5398a711502151c23984cd05b20cc40e686c3022e275401d8059155601b402f8a7a80cb2a0401484730f79017e0c189ac809300ec361402984c221a45398a7f0d921ad453882d1076602d45408473099a0d7c024860b0bc20ebc1ae86d308662bf4401824b0051012605a8a8108e60ecc02e8a7f0d6a29c4364826110d2012453f86b514e20b4405a83b3150211cc130886900ba0ac44c4805f096d01261718049015a12da024ca87099a2a045398a7105a229fc04084cd150229c41688a7306de0ec40ab80490762230c5408a7114e62bdc065844b0782254c1748064810312dc57c832900be036c40180290556) (q (ReplayFast.packedGroup 6 0x298c4f8896d1549150e1238cc513e20f4c6548aa48a7b29d465385df156514ee2068a4f098332a42ef84c1194d0876341821c8a6f27b453f4075949601d229ac6b514fd082e123820a8a6737dc4fa45259bee27fa291cdf70d3d14166fa89fe86eb21fc1ba44ff90fe3782268c84506e9129e4228de0893b34a451f427184e23402247c2711a05002e138800a84cb0994680446d84ca340a215c2650015034e06985b8883f034c2e0440d81a633fa1bdc9df0b650a2e4ef837a820b04142d9425f93c60a2a0c4c18904bd06f60de8a8687e30fc4542405b80b62a1a1e6c1090ed102a60c480a8827b260c09e40f3814e03ca0cdc8cb03350f2e3f98a8686b30d6454343418b462a1a0abc1571509071e16e81c6845b2c94543418f845a063a17cc34114e102f617c80bc870f28e43ed433593c22a1a06fc0df150107ae08181ea822f045c54342ed88ea0bb2185c10b093903ae0758a70858f1edc543429b870e2a1a145c7070de2206c51e89a084eb2144464883082db29d43eb816c843b1a441e6821c84b334242098692848f04141bd421b9a12104c19a420784ea17b440c41e1917e29fa0dac2c70aba132a0cec5e103c505be35a8a7e82bf18fc53a40f194e21b44078413d8e220a6a08ac7110601005600a8a72820f29d4540815f033a16844a481e08173086c482406780ce29f2039c1670661019e21588a8803b19bc4b040158bca007453d8a85002a29f453f86b514e208c405180670772112a033c2470d8e1b241a888bf0c1601cc50f879707d62c14374846d00cd01ce305857f145a019e20685a6802b29fc54283af0bca08c42898a810c162aa42408459003a29ec00a8a7713e6091c36381070d6a29c43638a85075e179403382310a262a043058aa9090216ec00a8a770332234c50980b9060201cc1e54107820e085c455410782121e5c3198a1e80e7236453a4067875e005453b8a850c1617941238a7f00ce2a0423d850480cf1b1c364835107ea0664448401594fe2a1412388690d8e1ad4364835114e208c409e801500ce091c54286c90d8e0d4411880150bca159c0c1813d014e1c8457982fb10d21ad453881130c16007453d83af09e6144c58681c3036a2a043bc85e700a20d7c22f841f0ad218d445584a7060229d40b782070515019e53e88bf014613fc0e140158bca1b243058015000200441dc849307d6169c2bf8a1f117e123c53e401d88b6029c2f2824710d2019c2688a7102222a1453f86c70d92232c1a8852309a229c44348a8514fe1b24363835100ce232c3058247020e01cc03384d114e22a1453f86c70d92029c22d85e5004600741a88a7f1196045440d8a2d02e60a8447c8870822b09642f280a30c162a0428283b9089501ce185823108b604442f2847b0b6e141408a807286172a044cd82a10f2e12bc185452394fa148c1d785e5046216ec27c8513017e2a0444880728a47008c00e44d18d6a29fa033ca8514fe1ad4538837100ce0eec225411588b61794144870b022a134402980690639091e1238a710d6a29fa28cca7300ae297a123ca8514e6091c53f88ab0002028c225446d8b7616dc53e88131501091e5428a73048e11b453a876488db2a045068a0116ba11b437d89a70c75091e542886914e6091c305847b0a320ee422545198be6141228ac0c7097113fe55d88a109fe29ea282c2310ef5091e05382470776165227fc461133913d6540891b0dfa269c30d4325917e0c92045c02100320b3427c808b0456157a278ca73018a0bc43ca44e1950e0c5c39a44db94e6031408844d78aee04ec3e284b884c729f41d787a68437389410d416982d213e413144cd9c2229f43378a9a898b2a0451789750dfe073c5a2858c89831e7c53b44a9851210bc41e449f8c16239a24dc187029d085e42688d3042d123e30585270b760fea242c8fb12b22a1a234ca73018a0cc423242b785c21ad415b4463950a182c59444598b76182c24385a68897182c576443f94c227e42b8866888672a140e0849e86d329dc02b856d06d10d1e541834712e510b65678a768843278c3a44401844a20b43a543d7890e182c1eb43f18bba1cda1f6ca8715962d7433843dd86a22a1a1ebc239057d0f46541892f0fe10eb604885488743278c1d040e794ea03dc07389e30ca22b821cfc2dd0fae0af2067c0cf0a650afe1d782be873b0bc42ad84630bd20f4208cc3751b7a211200ec01d067e03f2033c0c505e2090c36b80a70bca116c19f898d00ce073408e804d02310e3e1cf839c8713067c1c4419b918622fc1d6819a868b29ec1a2836b071d072e0e581fe87a729dc65d85df06c50f363dd8a64878317cc2c385fe834f0b2c0d343878afa2c541c343bf9506265432c43b3859617ea0fdc1fb0b810eb62158a7c80cf027c033827c873717cc4c34035806a0e6a1c6c01700222a1c247831e817700bc0e6402994ee2a0c1398367017600a21c0c8cb12b2275a1bac6990d3615c46ef437188b6029c1a28b1e85bf277c16f436994ee060443241719256228c329817086c73314531426184c22a021acc97513090d562e58286869f28bc2f68a8312ea09d219dc0210046007454085b51449024e04988b082b305645404339915629fa19acd151a550c1653d8dd105aa29b2157ca8704860aba033c04700ce1082032c61500c90ba62938aa885c7) (ReplayFast.packedGroup 6 0x2b3c53d45bf94fa084454180150821084654285e314fe29c402c84870422121c554421194fa084439f8461114d16ae22d8a728b371b1c53f45959bb6148a21fc43f1c31162666284ac839705ec0e58624890b1e445434417890a105a2b9ca7305f61e0a1efcd0907bd15c6332875a852f1e4414b455194ea1d4442e4543949e1552004c605001114ce35a8a7e8a472984292451392160fc2280cdc500b50266527809908190f7e52783de89db293c54644e599fa154226dc1e901c9080e09480e480b713fc02d40b99dd6384453e8e191c662c8c35389231d1e0c44101806f017113362e5835488bf118447743e78d762a841f3422d950e25d4116404584020814539845f008913164bc891a882308c4208445f88be115c2d544a7825604d409c84c488d73bb400a8eea88a329cc04d811b08a10f0e4a3862682df212c0b741b194ea070c0d883c281d303a407b86ac88a7342420988d087e3200429943e79c6222e43f643df9a220ece20989cc803b007448243b185d6213a14cca7301360a621d6c955089d0e762ed85d115210e3e53a89e312be1ebc57581ce86f311844ce4121890211cc090437788523894716435589da0dda179c0910cf90bae2428a7e859300543ec416794ea151c0b3406d80da2a1a078ca7101ea03c401f886c858729ec2ad8588857b371425342a385b605ac2a381a311e10a664bd890c850b0ebc289427d94e21b8c344863084b70f9c549423f94ea1f5c57a418d8f8a1bb20c5cdc70831042618e80ca8207040c11f818b14f618bc04f8a7c820729ec07b81030212196453f418b831a062c53d860b1502271c5548a7c8483151c175423f94f611ec540821714fd08462b988bf0b35007600e84cc83df0ec44e541d585822b8c15e40bd8bd602f20e3c55d09c905be40886cc823f38940a540e58f6a23fa071cab500a6148a060c37b07a632a2052c34b0bda116c4e740a18bbe2a9452640619976150a02dcaa10a66014e2b88dda807729cc050805706620304229403194ea0b2c12d402b94e6029c015400d801a182c0188a7d12ae00d45648a8705660ac415386030c1221a453f87cd00f20954029808b00b6014c164800d0c1600c453e8957006a2b245438a7f0f9a01e402982b315621f64158886900761774021405b94ea2b3c53b8725059207343e486c70d9229cc14c805b06a2116c05380590de62374486833304fa038c3df8777071e15042a981ee807705ac2a3803a80a729fc35a8a70807708443fb4031801a0acc1588869008600c404487d48063039453f800d0c162b8c1598a7308b6029c434803108fe056c543803500761e9419f805303360a8a029c00d15c60acc23f815b10d229cc053860b150e0ac453f82a70062014c28c8a770e4a00ec3d28329121a047c0898035038e180c3048b0f0106216c030813b00d2057c4c387770bb21efc3d885530a022b32030c0a50bb20d3c03040a5814a09f2072c02514e9029625c84bb01ca1ec2030c7b10971014e55e8932806300341588869008611f43058a8705660a9c3c8864d038607540b78a70801b21a453f803500620034119823f15de090412183ed14fa1f54021ca7300a60a62006ca7f10d200c40068043037e29cc50a8060808716e43c88035014a0fb453e80890fa9003653f800d0d6a29c201dca7f0d6a29c2006c011001a2bb4539403190d208ac1ce8a71059a00c41ce8a71059a00d42dc8a7f04561f3403c803b15aa0b22018ca7d08fa172c044809106aa0eb441c855f12660b0c14285f515ca0bcc23580310aa6010c1af87eb06522092052c47b0bca285a01dc3b3073a29c44fd8c1f10d20b3448f80350b7200ec0528ca71b7a29fc3e68ec10456393416181bf03822b947078cf5051609941e987bb0d061a442098cfd14ee177c65d82df151a0ab417f84d1088a22fc1158869002a1f2436386c91dd6045c5398c3505320d4402d8e8f014e1f8c1bc80590de634247128dc51602119c35084ff07be0c544f987fc87670bc453942c994e6116c26d40a590d20294539403b94fe08ac53a82c9035a00ec3e683f100f22ac21cec6b514fd02960d683b2811302941d88088842315fc516865d129a1daa092c9e71039018635a8a70809b12bc10881c4806b2a0c1a5855b08e61654030852f024a29cc22d804d014e00d2018c1c100610496541855b08e6143c1a5859500c214bc1b585f5014a29cc22d82f1123200aa04fc243093d018604f8a830bda156c239850f14e6116c092836b06da0bc448c87670356018413e412594e62a0c092839c844f1ad4170822714e10496541855b08e620dc04f8a7308b62a0c1a581250ab611cc2eb87b1024e0b840d5412594e6116c170812485570aac28c41bb94ea278c0dd45b9950e08c419a40fb94e6047407d45b3814e1c2457488228b4f2944093847086f70dec53189f112da0b7a2d1c1cf0de2282a2d0ca8d08262732256ca630ec61522101c443040612b22cfca4d0ec6107a107c6d5039a083c0af45959506156c26f458d8afe05ca2beca7513c615f22c4c34b08b615d22c3c5d50f5d15d653d85f50aea070a157ca870c160aba22cc5e304621162040c7e50101160e16f8a4c8afb19440b6457b903624f443a4577851a188a2b3c657128a21ba2acc55d154d155668484130aa3344415643f99322264c1fc4549820a))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0a1875f0ea627dc1ab8705069a076c2ac81cd00a201f42488afb03850176309805908a21562014ca73150a011401b8a7f00520a5c54387648053011401b8a8314fe166c2ae81a302020bec3648071090e00a457d86de808b2b3c5428a750fae1c1c07389e314fe00dc53d8955109a166c03880450e4a15441ed815f15061d4c2ae84870c2608941b34045806e29fc2cd8533150a29d43eb870701ce278c02e82750dee1e3c38981c515c21314022860a80e32a1c3c8806e808b00dc53d883514fe0a5c54e8a7d109a255402286290c26219c43189a309a6105c130405d95062a145398101006e29ec54e8a7d09e60bec24385e308b20ed411883170ade05ec128827e806f29fc5428105006e121c54387910dde234c03888d50e2612041b28a7d14e611cc5408a2f0bde25643f3848b0912246417b807501f61c1c3eb855d036e037c4f1863b102e01fc542805c80ff039c0a2815f12d2076c0c1874f041e07e203aca710d6a29fa038ca7500ba2a1201bca7f150603a43c8803714fa28cc45f82c8806f29fc0f18037150a06dc1064037840e03a43c88a83020a1204542860b05620acc15a8a7f042200dc5408a2f0e0e024411680830502193c46a88d30e2617cc53980fb014e0e6c51d807103060d7c4b4864503a202ca01bca8514fe081c1258211020a14ac54180e900fe21340db85dd1d8229cc0d08051006e12cc01f807513c6085c0b6424b950a003453d421183c629fa103ca8500ba29d2074ca8701d204145428493092a14b458a82ef036e210a074ca7f020a2a14543847b1502081c53885e504860bbc5418481042229f446f80e90d8e1c4c19781c484232a142088a86840f29d454382ef020a2a1458a81b710d21ada082ca85036e0414103820d859a21a438a420786fe29fa0f1c6b514e106761568262833329f445f8320820b0acc0828a830e1229ca082ca8514fe04143058a87145e1e440ce822d010625d446a81e30e0e278c2d984f50331078e542805d14e906760f18a7d020a08440f1820714fa2a145678a7b049629fc4348a7305ee0672103ca85021d078e0828a85036e027c5438791145e078c103837314fe0414542809f010608b454388d511a60a3c3898a85001a041438381e30b9e027c5438975145e1e444f1820d03c621a44d5420d8afa08340b68969008a26c44da89a70632218c4d0428f950a017453a41e385de0acc0f18a8514fe027c54381050106234c46a822d0f220acc14787070e260be4542805c85f315f44b48183073629ca147c05d14e9078e0f18a82849717dc53841e382f209ba082ca7f05de2a0443486b514e203ec5428a7307e60c140828a81150a003453d884d0d6a29c41828ec100ea0f9a082ca830e9612fc2f681811056155c283811b08c2078c45f873e80eb1ad45388791002a0fb453e807f0d8e1b241a8846b186a091c2158a8500ba329c08284ad08da1a4460f8a730fc610341d582ef150221a407d80a714ea0a9c159824b05661b1c3648351002a0bbc35a8a7101f629cc0538461126222842ff83c115160fdc03a424b85f225640cc81d9117a060c545824b051e2c3c08d832685f32a1472682b3054e1e441f68a7d086238441a88a81001a37444348e2507860f0417c87090aaa28ec74f8dbd06250fde0bd81ee86273a3c34b84d10c861114501831287e7158c05e43e7950a29cc0db8a14864f05a40e643139d1e2a040728a5107cd067645f899d002a118454186d903390c2600a8a82860b2a040878a84851f29f4586832707ee100c205891483c729f453980a703c6044c444842f011a103c1f9844d051d071e23985ed068613ac0e3414b9d3e2a0c712814b0cda24147498ea50f5a16f41ff82e7087a0c4c75a86731d623acc23a830884b3002c12c406794ea29cc23b84f300cd098e6de8a7b1ba20b5455141fd983e1bd20b3ca730fc630d437a859e81bb371418240d7914a228c2e484fc80cf29cc17d806680e7152c0fe406794fa0ebc5398a750346151c0b385b500ce01cc586832704c61e6c10280fb01ba035a2d9ca8113c61cac39687e08b170bec2d9457180ca296a292ce250d96014c71845219c4a1a943508e310862383c28040538a0a014c29244a598961b9462440b38166070a23ac9d30a1a225220ccc4b18922a2437285d2869f329c23342eb9ba229ec485834e854b2a0c23a82a485030bac140428d9a3e0a3468e43cd8046008407241e5821604ac28f4137826e04e428f40d98032006c07240d78d52035c06c81e4808b011454281b6870f2a0c54384f70dde17cc475437395061bb423984a511590d3e16a8aa0808b29c455d8a7b070e29d40228a8714fe1e4421a8707069e29cc1b980a71506020c46988d50afa1c4c4b4818304ed0e1e542805c86e72a14543879100b229cc1b9875d0eae199433083910c9222aa12fc3cd038908465438a7f0f2222fc1a0864912fe2972022c231008907de6de827b0832149208fc11f1209050e4a183868283050c0a0886a808b2a142df8045028605045678a7f14f6206c49e884d10e5011653f85bf147a08445418a710b821ba42e28045043e07dc5388a73102907de53a857d0bfa1bdc23d825f064a1a32022c6e900b2127c1d785fd14ea068c53988a708c226740f088c1064a111c2b88493092a01142c5852103ed17162df8a9d0b83) (q (ReplayFast.packedGroup 6 0x1fa40ea40df880a244a02acdc51d1e38942908525086238b418a89231212041a018c7e901bd009e54085cb14ea151c0b58989035a0b2c34a803103ba009c2ee89db046e12e42248055112d041e7478a811d26063c3d685bd01ee08b40fa40eb94ee1dbc0b08640809f08ac1d280d91242013a06fca8501be022453e40df950a29c406f80eb092e03f2075ca8514fa037c4c48a8114e2125c07540fd95c629aa075c5cb04561a540d340df88262a147088a7b05aa37446de828b19ea099409e80c10f761a5c34e844519fa32ec53b8a7114ea329c2ef82df151a0ab40758e9f01fa125c3058e1104c6104c7478a811a6a08ac3018609139a3934539803b05e2386476081d501be0b1408340fd81d62a1407e849714e1041e053847108ae06ac015812714a103f653b8a7b1d3e36f46e88413051633d413280c10f7632ec65382df19fa29d42ef8a8d055a190c70882d5027a1a5c34e84451d1e2a0453e8d35139a00ec6e28e1901de389429085250862027c71682fd061e215c35f80fd1d26072c33684530d0d03f63d6810105ce03dc76085bc81df08ac53d8a8313e629c453a8657106a29cc1788ad914fe213435989550f1a0ff424c83bf072e218420a40eb94e214d454084051b7a3744209828b19ea099406087bb1976329c16f8cfd14ee29d42ef8a8d055a190c5428e1114f60b5409e86970d3a11147478a7d14e234d44e6803b1b8a3864075860b14fe393442688f31c4a148429284311c5a0bf44918ec1121205ec7498105031e1eb404e40eb9c2232ec65382df19ea030467e8a7714ea177c54684131a6a273401d8e19150a0a2c13287bb055a29ec16a8dd11b7a04f434b869d088a29f46de8dc500762a042028dd10c8629c474780eb14f629fc42688f281d7389429085250862027c71682fd061e05ec760810505ce03dc2de8eb902da3a4c726890881bf0a0453e40db88620912060c28b0181034e4918311034229e4058c1051d7202760e881f4811b2a1c469864880f73ae47498ea500e705ec24640678a9230d2031ce0f04c500867128431004101461948760808303dc0fa401f8d7e07ac0828eb11d660b9c286801f01ed00863508020805336f47128a7b0076371401480e30a4a0594100403d84f6295201cc4070ed900ce130837a80530b54282401980322b3c53d4019806e2a7400c4021862a08ba00fc063041d006653f8019006e007c4658af101dd007e00f8029150229f45428067150d00665418029150200642398a8480332aec00c801f00522a045418a7514f6008454282a314fe29cc01b88cb12aa007c53a802905c229f422787910d6a202454085470aba036c401857f0302037a010ca83003e29d40148a81150a068c2a38156803329cc541801f14ea29f40148a81150e16d4010856d150a068c2a38073018600cc00c85c9007a081408383a3074e077c18b839d0496117414d88c7137e181402084e900f6138a019ca7d150600a45408a73150e00842b68a83054a17844dd845b069603f404e852e80432a1c53f8a83003e29d454281a300522a042a38a7d1012157401b8a7b12aa0cec539884d0a7206042f18039016220ac29b80510761007e55d8a7f006e09cc465801f15e203ba00fca85036e09cc3c88a7f0fae10d401b8a7b12aa29cc465884d10d21ad453e844f00522a040698a830066006400f802103b6023408d867508a2200c07582a700b200fc0c687cf0c2205f437c834d06721004314403395060604542855d005229f40db827314fe10d401b8a7b12aa29cc46588690d6a113c14782a700662a0c0c0855d072a2a02147ca73150a06dc50a40ef8b3600540de40338ef2012c01980ee850310c413fc6a3146a080617e820083f304140fc42458d4628d40f9405194e60bec12286df118e01442284273950a022453e42618ec60d8a125c36b0f81090671681e5148901762a4876300b907ae35f81ea83c73a4c0d0816d0f5a04140f1422f8eb20802116c3ff04231afc0bd84051d3d083e48485bd1d261eb2106ce9302d9082e6e88a7b05aa1a72103c1651c5a0c540a282018d76248c082885703f307d475c81d083e70c5449186bb10ae07ae0828eb903c70b9c0e8c5bd01ed072e72083068343110c35e418f88863aaa0bdc8b50d7905b645a8eaa82d338cc72341659c621a920a2ce311c8d050e3418692827b10ac348400b80161a42090c6830d210416775867682033bac33d40f79dd619e2074ceed0ced039e776867881bf1f641c340dd803605a204cc549013100262b0800881af090454040d388f60482059c2f314f9026e301816480e71804039408988222a1a041c22f011101c603880d280ff04f4541407d88f2063a03ac0f703d501c61bd840c80bb082c5314045888a1a8a01dcdbd01b900e60d182fb007100a6542802914fe00dc01d83f504ea22aa01dc04500ba00ec53982fb00ba015c53f8045150606042ae8037150e1e4451788cb070e156404d845b141100ee541855d0302068c53981ff04020bec02b80c3090e25cc0f983470ab200ec36f809b137e28240e5837d135d0176541855d0052011453f803714f6255454e884d14fa21a436486c714e601c424381810bc609cc1b382fb09e623ac11283fd114a035c2e4805d14f629fc426803712aa2a0c243855d06ce08941fe81810bc623ac53982fb04e6) (ReplayFast.packedGroup 6 0x9ec70c85251c5a248c07c80ad016a27f20f4ca6104061d1a003c2e103d22a140038a73150208e42db800907c107a65408a85001a00c2003ca83000e29c453f86b302fb1abc1a8414b99ea3074538866b03f204dc0f48951146d007e6e2814a800f36f461a8a7d000e10a474f8a8314ee092c2ef8e0f14e229fc760820f1a6a393400f86af11762a0c03f86b3106a097a00fc28b19ea099406087bb14ca374c321813d0d2e1344222803119fa32ec68484131a2227341028dc5003e052c70c401f9d1e1a8c51a82fd150230745388923048a215c7588eb313a214344e98aaf0b5e05f400f420f950a2a040068030834f195c39381a683f71abc538414b9ba6376c0fd405b83d204dc2d74055841e23d2003c24b00622a04542800d000d0026540847b038206fc55640079d82383c60e828b19ea099406087bb1a6a299410e8cfd1a12344420989cd06ea11141158e251d3e29dc2ef8a7d150a3a3c5408031197629cc61a88dd046e0bc465381db084a371c27f805b02ca393418a8dbd04f6149402a89230b6e11ec1b883fb0012215c1dd86bf1072052c26480070a8a1504098424b849629ca126ca0f0cdd092e53a8a85046e29c435a8a7e846f08ac1788268845b288c2ce420f826a16ba0fcccf50cd60f3406c80e5053e07e2102caa107e20f3406c829f1399080648c804283b732ec0ed8a7683f733d460e8a7114c2035409b81fb0b5e04a426d41f98252001a0f9ce1901dd07ae4e1833f09f5078e3ff80e2816b2a2400340559d3e2a0c7128e8f016a2a02018c055150e00c43058a84806329c401881eb14f6078c0c78a7483c7078c02a8a87150a02dc53941eb80aa2a1c11c8a81066a2a120f1c5f714e1015653885f700a9077e20982ac83bb0f9425b41db94ea329c2ef858282fb11bc0be866e816b149470c8e2d0169074601d8e18835717cc2f2858483471294544865a82c306fc447407d837e01f202ac05514ee29ec1158a7f150a0b8453982f103aa0b7416580b082af0704556405580aa2a12077c66f02d2248c0ab84290d46242407741579c4a14843368315162e3a4c0ab40ef862a128205ac3151246215c35f81f3020a3ac475982e70a1a274c07b8895041d02b671285210cda0c5458b81e280ab01540d687e914d229ca02ac0551c1e0a2c67a826501821eec69a8a6519fa29dc53a85df1976329c16f85a105d6374448580b51d3e00c45388a7f12820874105844514f629cc229822b05e2371c13d8e19015a182c57186030c121fa472682c10d5e0b140b08ec101dd058603f8719072503be7478a811c4a1494716820701f210dc23840ad9c9a01547078cbb194e0b7c69a8a7714ea177c67a8453018233f42d08dc704f6386414582650f7629941758a81043a082c222803114e21a1c760866f02d202b42db847b07f60ee41dd88390cc502d605a81ad14e61fa453440b580aa383c65d8ca705be34d453b8a750bbe33d422980c119fa16846e3827b1c3229cc1788ec1051609943dd8a6505d60874105844500621a1c3378169014e14fc72680ad0c162a042db80a70bda08ac23983fb155a0ee40e080b4815b248c6de82eb1d1e03e42148e250a4202b407740f992463a3c351890901df0bf408340ad986a29cc60e8a71162e2424336868708321d1a02aca85006229ec5388055031e29d405686b901f902b65388a7b006201540c78a75059606b4115891d14e501565398a81013e3a3c209828b19ea099406087bb1a6a29946e88dbd0c8629ec01880ad150618bc538894b14ee27cc74f821d041633f405382f100aa255c1f18a7f1c9a342417086af0d66213468880fd038a23bc4e68a750e461c4446d831b1d821154014405585e22a0404f822b051633d413280c10f7634d45328dd11b7a190c10e820b14f60b5455a80ad19fa32ec53b826914ea329c2ef82df1d82168401d84530d0e386c726805505c203ba05eca890e8d02d6178822b02c102b65398a7114f600c4056818f14ea06b417886b906c102b653d8a7f109a00c445f8c1d051633d413280c10f7634d45328dd11b7a190c10e820b14e2252c1eb8cfd197629dc5408e8f080a39345398c35034617b4053822b05e202b41f186270d72117c46d80fd138629d41a185df09f216847608283016a00a2056ca730fd20bc411580a70bda16b454084730576075441c82c5059e0b641a480ad0a3a14a425e80bd09ce13a407c8457129d069e391804c83472a0423985cb05be11bc65381291512151c1aa418f9036278c56140739d7201ca018c03114fe1ad45384031950a00c40448a7c831b2a1c30582390b76111a0bec4530cd505b6165822b05e2057448c81d482c3247415d891912ce05fc126828282af063c093c1a103f100c60188a84813b05ec35f84ef1d4100c6539841314f629fc4268a71024e3a34708828b19ea099406087bb1a6a2994131821d041611140188a7d19fa055c05b8e4d11e6389421881650eb20bf44918ec1013a24247168e19007627346848d1082af0bc41158a7b14fe00c453b80b105ba1fa40ea409d9d26063c04e40b194e229d4359865713c625141ea86af0789027604e84ef02f602c204eca831d420f5c35f8ea5020a3aec04e4127950a29c409382cb045629cc17886b903a9049e53d8a750062278c5388a7f128a29dc115865707f20f5416e8a7305e2))) (q (ReplayFast.packedGroup 6 0x75476089b70056034416285a7005103e65388a7f128a023c1f180d514fa2a1461a8e4d15023b0404f80f90d6a34d207cce8f011e0b546e88dbd183a0a2c67a801f04ca1eec34b869d1c2211147128a7d08621a8418a8e9f150629c453282630eb200844918eb11d66041c4e989d1138216bc092803a81ab001c539805708b60b842b9404782aa011a02acdd31b7a03ac6e28ddb186a33d460e80d500aa04a420f405599ea30741bd8cfd1a2236f453d8a7101f2298420f813700a9049667a8ca700e2104c4e6410d94c209ec1e6813700ca267a07ccdd3093a1e8c06a40ef9c5a036452240eb99ea30d406840d785960e22068c54919fa344414689cc816b182c3e54097867e066a047ca7b000e0b8428c405b933e19aa01ec6b90ea9009e0688042803f099409e4007950a001c5718a7114e6007c53a888b0d7229a200fca73000e2b8c538801f11161ae4534401f99ea0a2c13280c10f7629dc2ef8cfd1976329c16f8a8d03be29c40038a7f0826182c54380d7027a0bfc1ba809714e60bc40188027186a39342ad8ae3150210147608dbd1b8a13fc07180eb1c1e00f40758e0f1502009c6de8ec114e229dc67a80c119fa001c53f84130c162a1c65d82df01ae025c2ef8c35128a393420283e3003e1ad469a403d9c4a00d422d800d014e34d426c805b1ba61ae431784ab016a1d0c0e9803c80b736f46e28c3519ea30745388ddb00b638942808dc509fe30d45398e8f150230745388e190a4a03bc71680f91c761e7449288f50cd6068c4cf405b93de2984047805b133d007e6848dd319ea0a2c13280c10f7633f465d82df151a077c280813d05fe0dd46e284ff01c63a3c5408453003e052c0f940eb9502009c018807d008d025e0188027150229f403e8046804f001c0138a870c162a12013ca851d82009c0038ae3150229d4538803114e6003435c8a68804f001c5718a81006229c45398027001a1ae45344027851633d413280c10f7604f467e855505fe34246888a7305e2104c61a8a770bbe29c4003802714fa255c03b8a7f0c062b8c304860b1c1e2a0c54080311976329c0ed8a9906ea111404b8a711c9a29fc4a58e9f183a10a41f18dd30a2603ac35a8d34812f029c22d800d1a6a025c4f9884d0d7218bc44e8a5711de0ef43a280c70e8607144ad822d0e2219042038a29024903ae16f8d091d1e2a0422987fb1c3209fc51a8eb10a0603e4097824c812f383c60e828b19ea099406087bb14ca087408c84451c4a374c53b85df000e39343058a7d1d3e3a3c5408cfd197629c416f80d70a26242c0b28097062a267c6258c49094a2a2437189030ba608ba04bce251c1e29f474f8a831d1e2a046e387fb1c3214941038e2d1d623acc23a80f8804f2a145408031004e11fc023408f9b7a37146ed810c804f001c5718a810062009c53982f11d8229c40038a7f15c6182c540803114ee177c0478a770bbe3b04538800714fe25143058a810b962a0c01883e3008e025c0ec816314fe01dc25c84ab01d5023e053804703b205f40188a81001a34d42098cf5018233f46848d11139a08ac53988dd008e058c0038ae302b6029c53b85df05e2180c304860b0b9629c42888553097204c404786b9071505f60be86b3109a0e4435c88ef016a220c560856682fb0a2c67a8265018200c4540800d1a6a08743dd8a65008e058c6de84d1082633f46848d11139a371427f80e3045629cc46e800715c6056c61a8e4d0c0618242e58e9f1d1e025c00f84b900a600842818131011d025e67a8c1d018233f414582650f7615546e98dbd0c863424688841300622a040068d35139a371461a801f00a604f417f811903c608ac53988dd0862001c571815b02c6393430186090b963a7c5418e8f1976151c2a08ca70262283c0478e1b097609fc51a8eb301f2274c557829c811f36f46e2803119ea30740608cfd051609943dd8555027a0bfc08c8dd30c86078c65d8c3508de2a041948d0914e608ac20980071c9a18242e58431001a237469a804f08a6007c0fb866b1c3628d407c829d0cde329c70882cb07d21e2a03bc6b314fd011e53982f108fa08040af402794ea009c2a38a7505962a040b585cb09720ca404b8077011e1b841548257008e24320afc5ad0fa9035e2ef8a8d1532342452640c78d6605f2056c4d702bd001e53982f114e200c45428007045629fc540847d0b5a20e415b4077950229d40b581b280132a0423d8a7501ae0694063854702d616dc11c81ad059606ca003ca85000e16e4540400780622a1400380ad04722a042db84730ab60bb403e8009077601da086c1e904f503ae195887c816b0e141c1810c807b30741458cf504ca03043dd8a651c1e36f467e8a770bbe32ec65382df0b4214046e2821d09a21114538865714fa2504018884d026621bc4518887110a03ac2d784d5133e1d6401e80f8815b307465d8cf500622a147078a770496177c00380c119fa0a2c13287bb0aaa104c7268a81045629cc61a813d05fe36f4268844508e63b0439c8ca71a12076c6888a99015a29f42148dbd082633d40608cfd1a12344454c8dc5051609943dd85551c1e140409e82ff09a211145388a7f1282393453b85df150200c465d800d1a6a109413d8e19146a03e4337814b07c6374a056cdbd1b8a13fc2808d09150210147478e25001a17b451d8d35084a) (q (ReplayFast.packedGroup 6 0x156c53f8a71128a010c53a8029000e06041b481ff0eee02d442881b714f60da453a855b030207fc3bb82f714e2195c3f483bd104e1abc3a140b594ea195c39486b909560ef43a188268133232c4a28a7513c6195c53e80d513d6013437d8723120e186203dcb5b09ed016e53f884d007a2a1c53889450725013653e8a2d09b9012e6ed8dbd183a0a2c67a801f060609943dd8a6509a2038c08680531d1a001c277804b1d1a2a1c003897509de36f460e8a711c1e384406d88bb145a206c0d484230742386c28f858f00b5012e70c824501b6243a021ca8514e606b43f48a68807729e4746807a805729e4093402994e229fc4a2802b14f6213401e8a87072600a2015c03d14fe00a4538814b00560534021402b950e232c03b81bc805329cc0538a7f005629ec4268a71128a00f45438029009a29d43f28657029600ec4f986b308720e440e2865908be1ae44168745136e0c2c18c827d10c20f6201dc02b14f60b546e88d351b7a3074145804d194e0dec236813d06061a7461a8a7514e232f416f8099075629943218ab5007a2a1c53f8029150a29cc53b8e4d07e606dc0a580a705e2389402186b3018e01bc05b804b0c0610c470886a104c61d644918311016a29ec3598a87018e012c06f812f042e04fc684826f1d82344474f80b9076600ea05ace8f016a1c2453b40b59d3e3b04083802113823ac47598503016902b661a8a73144202f2026ca73150a06b417887e906c1012e543862f146100a65398a83007a29fc02580fd150a34d4021802b186a29c435980f31c9a00a465d82f10fd2075454185ed014e093c58340299ba229ec16a8dbd183a0a2c29e846d027a0c0c34e8a7514e2052c3598ec115062a1423980811d1e177c65384051d420b7c04c83ab14ca190c55a8029015a296c026812915121f1426640f394e2052c01e8a8714fa1f4405b804d065603cc1298251099d03f654281ad14e60bc453886b906c1012e54185ed14e6029c0218a77160e2a144b781c7009613e2015c03d008629fc0818a8714ea05345398a7102a610e4053845b05e22a1c3f486b3018e00ac1c880b7058e17cc07e415382b629da0a6c035150904ce1558a7682072a140d68a7305e21fa41b040fd88b628ec14c889b138502de05b8a8681a7248c18880d309de041a05bca7d0fa2203c51840ad94fa38445508a831d421014010404380862a045428a71010206b45388a8114e60bc404087e906c1023e2f6836d0bea05fc1e8406f8f720ada021ca7114fe00f4540808f008629ec543816f0d661abc3c9806e808700f453f808f14e22a0454388cb14ee010c51783cb15060da4539408f94e229fc4a2803d150e2a04517808f1506129c0818a7b109a05c410b80ad016e2a143f480fc815b29d409787e50cae1c1c210814d0159040e53b815a816f29dc53f8a8105de29c402182b6811f29c45408a77008629fc4a2803d150e28bc1778181011e29ec4268171016e2a1c2f68a7705de2a040218199150a1eac36d8a7315fa05b205bca75025e1f9432b870713c61ca430b81950b622a143d58209084202b609f8590811f29dc0ad40438372067c097403d94e229fc35a816314e2010c53f84ab011e02b454180b714ea2a14081803d087204ca01eca71150a182c539803d14ed04ce35981c4816f29cc05b8a84815b010c53d8a7f109a058c53889450956023c2f080ad14e602dc54240ad94ea1f9432b8a85090e02b43058a7305ee06dc46740ad94ee0204540828514fa1f4434781e114662b5c099832b101e16dc31681530f5e1d0c056416394e2058c35a8a7e82c7058c0878a8482c7023c5388a8114fe29cc0b18081025e06bc53b82f7150a182c15b416394e602dc54241559c4a10c410a404380860dfc53f404382aa023c0b18a7514e60bc453887e912961a3c2f28519008629dc0408a8114fe07ec4578a850c1611ec19e8035050a0cb432f84390a2d058e0b1860b1509058e53f8a71150a06b442c415b8fd21462026ca750cae01340d381c882ab29f4542815b150a182c5388a7f011e055404081ad10b1056e24f8a8082ab182c53f8a7114ee1fa435a874c8103020453a414b8d5e29c2097c1e714e9023e0478a850c1503e606f8e8c81af10c451a408f94e2023c35a8a7e811f023c54287e90309023e542860b01ae001c53f80f9011e29f42dd844681f329c453a87dd122e063c0a5842d14f5035e53f8a7114ea001c0978a7d122e2a140478a7301f229dc0a582dd01ae07040df86390926197a0a5ca7513c629c432b81fb0fbe0f52097ca85031a023e047860b1509023e5388a7f0d6a29c40038a75011e29fc0978a8514e62aa424a84930b5a20e448c83e082630bc455485ad0926125410082e8825f29f41e380d481f329c40db82f7056d013e1d283a9009e248412a404f87520f34027408f8b6e023c542847b01f207040df8aac81f329fc047885914e1035e16e87dd1239035653e851b0322245a047c60b1509001e0038a730b16023a068c03b138102d6285812f13a215c401d408f811e2a040878a84811f29cc5388007011e17dc11586b901ad023e06a8dd1000e29cc17b8c3514e229fc4a2808f109a393474f82d51b7a3a3c540828b19ea007c1328ca7150a06dc3dd86970d3a03e42fb88bf1a6a299432183e30d7223bc05a82bb08c208ac30486031a12) (ReplayFast.packedGroup 6 0x23c3648a730eca01b203eca85011e0034047886900321e4400a8a7d14fe22fc5198a7b133a29cc23082c90f921f3c0bc82f10a0e26dc54188db0e8a17b403e81b5030609da03eca830a5e11cc1ca89c509bd014e121860b08e616dc03e8157142900665428a87011e005453f801914ee182c121805306de213453d80df14fe014c4268a7b001a023a06fca81043e12bc0ec83f5150615e4219865e80a72a1c08780df002a29f4540881b147a090c3058a7f127a17f44f18a830af20c9402940df94ea1d9453940c79c1e14043d18e0f14fa1d640a2824109a9023e542880b14e5023607e8a8081032a940634053829e03cc5394015950a00540298081011e02345408a7310d229fc46580df01020054029808f011a003454040df94f6255454e86b5089e1d841948023859a08ac1a980230661023653f879111960234496897f1155023e040801500a6023c5428a7f052e027c540408f95060f5c542408782760f52040ca85101629ca032c0f914e9014e0448a84806f29fc4aa884d127a22dc3134015803229dc0298081002a2a040438a8519763a3c04f800d186a29cc3f18061004a29ec14580ff027a29fc16a879101be38446e884311c4a36f47268a75194e177c16f80550d2e150c032826315a2008418a8923011e24247168a450f4600dc35a8c1e810f2a1c04f8a84810329cc4058a84802b014c53f801914ee005454380810f220fd404688aa81032a144058a72802b014c0408015150a182c53982cd0d5502060448a8480a72a140298025150a202c5394053820a2a140708a7b0516006465d80ff027a0b546e88dbd1c9a29dc53a8ca70bbe0f4c16f80550d2e1a745398c350fc6014c5408e8f0102150c32180eb006e17dc60f408190162a12029c01914ee2a0c7508a85020203840828a7514f60a2c1e98cbb194e0b7c07f85df00aa0b546e88dbd027a1a5c34e8a730fc630d453f884d08623894726808113c6307c2a1864300ae342401b87a301b6148c7088021127a22fc043857b1246189c18880d310f624242b48e2d0f26014c56986870d8e040a082ca8507ae2a0a070ca83014a29ca05dc0e10175040e69a830c82032a1c24382ae81ff033c61a40419b7a29ec6e882d50f460102079c76501e503f610f80e881f3195447440f3803229dc11f80c505e2090c1f0839f035e0a42075ca831d4200d420280411ba21e8a066c80b14e50106712852300ba01044918021028a383c5234041862a010200cc2ef150a06dc00c80cd0c9503a653e88bf078e12bc0a340e3946a0ddc0b4408f81a6083474f8405011d037e54388bf158d037649e83e280cb1a7426883cd026e01942a1404190ae05ec02040db88623894291802112460c445228e2d1212034a047c1a1008301ec047804081a729e435f806f03ea03dc03d809901a61e1206cc92301ab215c03d40d381f23a3a005c27100150346247800a819f02b424740c789da0eca060c3cd01b20a7a013c2f1004d02f60c5843e8173101474f8784806f0b5c684802b07be062469a8037197502d63d18a61148102c627681de80670a2c01980c0815b0184123858881333aec55f408f9d72040203dceb9157d01de6e384fe80e33b04074406f9d82041202ecab502c9016e222816480af2ad43504055949e0eaa029ca611c35013e31b8a70806300c4539402380460372025c08f1505011e1168a8680870584542403d805632f4237853b14ee2a343b1807080770edc067403185e2178c05383ef004e14fc18e402f999e33441118228805b1dc43ba85868057017406040299b8a1652013c02714e5008671284310eb1000e001822a803f2a1c03d85fe8007000c53f86b514e1001e75080350075000e542803d005a38945388029000e010c53a8d351b7a0a2c67a801f0606099465387bb14ca1344726800314f6374401882d5031e190c55a8a7d1c2229cc21882630d421d6449183111a121c2407580d115063a7c2778ec10055000e01e8a870052001c0218a7f00962b8c02b8a7305e2000c53a8a7101621fa41de40039ba634d467a802d14e2000c5418ec1005e13bc74f80a708b639343048e251b7a3074145801f0606099465387bb14ca134468488dd01d6371427f80e30a420154292805301a600844e0811f1d1a22fc2b580470b96013c0f58cbb015a19aa02bca7702b5012e5428a710052001c0218a7f009629cc53a80b713c6195c17887e9152e2b64503402f92ea29d44f1865714fa146c06a8a2d0d1600ba001c45b128a29d44f1865705e2029c05285ed0702146c06a804d096a05440cb80030a11012e5388a7f14ee06dc037402f8df61c8c0a888e90b4500b654280290086016c53f8a71000e29d405b802d15c629cc178807714e629ec53b856500ae116c1a28132805b00a4003804314fe29c453a8a73016a00bc01e8a871506292c4ba802d1c9a3b0404c82f11d3e36f469a8c1d051633d41328ca70f76299402d8dd30c8629ec4f18657017230d40df81c1035e06dc4238cbb0b5e04946e2815f009502d65388a7f14ee06dc037402f94e60bc4538803d150e00a4003804314fe02d404c805b014e00ba03bc07714ea278c32b86b909560ef450381c4805f16b453d834b08b6156c29f85750bea122407f802f0a1102e615b8a70816b29cc05a8a76816f278c4088598816b0bdc0db805b14f6)))) (q (q (ReplayFast.packedGroup 6 0x1aec03740298052035207bce1114fa10c402240c98e820362043c22b0f86021c064404988c2229a01fc049007d036654c802f1499025e19f80970de6270a06acdd11b7a015c03e8071862a01c203dc6bb00f501c635d807080f70354004407181b20022037c07b0011008e0118a7080130024038806e816308e4058400f801e29ea013c02714e5039e01c826c80d333d40344009801207d200ac0150005002607b800901cd00160028a86806300c454340df81be2a1a038c00900e1025e04b8a8681130024044410f82de2a1a086c115150d01fe03f8a868213085c543409381262a1a083c381150d04162a68a868207153c54340f190fa2a1a06ec009137103363178a86819727ac54340c993ba2a1a062c997150d02e600487328163002447040a1801223da04ac095150d027e2b48a868137002411d408d80120c7a045c8d3150d01e64be8a8680c72604543405994522a1a026c799150d010645f8a86807b25d4543403b92fe2a1a01cc983150d00b63cb8a86800b2a1401d800d14f61f34004803b01361f645148a230456000c00a8a7f00f20a1c53980a7007a00c44f980390e4a0bc443487c90d921b1c1a886f31602102414984cb0eea0b4c203805909862274234846510f20014091802d03d900e601e8a73159e29ec0538a7f006227cc392809b10d20024306893d0f9a18bc4268a590fb2297444e87c90e8a288c3888038807b30d412380090006005467a8265027a29cc17887e30076022c209822b14fe026c4348a77197a2b3c53d8dd11c9a17dc3dd80a7183e00f415682ff041634240b38a99121603743e6899d022e236c3848e8f14a23a7c020403b950228b43e680a1059100260048a8480631fbc1ad40098c1629cc0188009000500c60018049142a2bb40e083b906e2120c0184009807629f40048a83009a03344cd404d94e60134405800d1501014e653854919ea32ec55284ed15323424047404d807629f45398a7f04720024541860b14f6000c4058a1500c607040df8a810bca11ec50b403b94e600ec029860b0099014e01f809f150101360988a728093032404640098c16121c1188009057e29f2021c015000500c601f8a80801300c40048a7f109a29ea018c00906de182c018899914e900c60218031001229fc4288853078e07141eb81490a35010e01880090b6e156c11c860b01960ee42db836f14fe121c13c84b108c6000c00a82cd047900c6004860b15020dbc2db855b047210cc0218108801329cc00180b90c16000c1668a73018a121c1eb8103016200c40818a7f127a000c00a84870c1600240018a7314fe24f432a8ae700a62a02004c00900921cf2018ca7f127a0784049804d0092245c078811d0cb600c205cc053150102c600a82cd14fe08e40f0860b14ea002405c8a2d0126012436486c70efa1b3c0584103800629cc051803f00a62a02076c0ed14e503d60ea88e5037e14b205fc3eb150d02a6144881f017e11040b9408194ea29dc2ef8cbb194e020469a86b514e630d460f87e30151020653a8ca7010230d2076c11d1125018e3748af105410176540854702d614543b5402b94e630d43f1802a80af29ec16a8dd11b7a3894321805700ba10c403140a1917e29fa04dc8bf14fd00be0018a8501da29cc17086090c0608ac04d8a770bbe29d417888dd014200ba076c09b14ee177c53a81ad142a29ca04dc09b150902ce4658a8680a3014453e409b800608ac6688ccf042608641778a7305c2237404d83f301422a42035c1af0e4a0ae201fc00314e62a143058239020602cc01f8a8305a2112c0c18001071a0c0452e403f807e29f453d8a7f0dd22a145398ab714ee040c05982cd0472031430582d10bf2112c03581c10926197c08a8a5c81672a144058a72807f2a14539880b002a257408180b303ae00fc09d8a8514e62adc53b89e30f860f52059c01512ba04ec0818a8514e62adc53b80ed0e4a02cc3ee8765037502ce5428a73002a03b40598a7b059a128c04880c501ea0cc42258a7f0b76182c008801709260c8c2708a67075a0d7418440ed950a202c53940b38206278c04882cd14e6031453d8a7f01da063c2d4832b075e02ca081ca8514e61d9453a41018a022a840608a9881ff1bc43d781cf0e1e15da075ca770ee60504199406989da03aa009ca990a25003e0018a871a6a076400786c90721003e69a87cd059a08d454380ff003e01a40808a7d02062a1c07f8a851a6a007c0bf8013001e24bc2f981d906b20f3c11285691155040e0528a7280d32a0c3ec89dd14e601a41cd4101950e03fc542800f002634d445f81010f9a1b72080ca83125e156c28740ff950234d40068a8481df104c6848cf5048e099410d80ee81fb0b5455040cd8f9a033207cc015000503ce19587608103152453b8cbb0bbe0202024c9e3124e0122077c54909c902c653e893d016100664f188a3003103ae20982ac81632a0440d849a80c333d4123826500c21eec65d8a7714ea329c2ef8aa50161038621d81728173182c110409980f602e404c40df82de0ce2047ccbb011e29da03ec0210f46389403e40c79b7a02f203ec0c7025601f2050c0a70225023e53a8ca7014102361dd85cc80fb38947078a7d0eb2051407785d280db01ec04c84ef1d421e1200cc65510ed005653f8015003201f40468a7515022a1410f8a7d117e) (q (ReplayFast.packedGroup 6 0x1eec34b84d11d1e21a454184730a8e3934263805d0ed60cc43bf81dd1c1e00e654184051d42018401a80708063005c00680cd0006005c0208039008e00340158a77006227cc54280050086011406e80b10e5e02e4047805901aa17cc04281791156076405f8711127a0de4426889d0092102439d825a809306c429880ab015e106a022c02d14b900e601c806314b9003653d8a850019001600b80410d921b1c00280b30f99001653a8017000a000c747802b1976010c67a8271194e099c53b8a750bbe0d8c3dd82df00d202045428017150610147508cbb001609c43dd82ff06ea00d401440239c4a0dd4568890b1492036a007c00f0b5a0b0a00bca85002e29ec00640178d6a000c53e85cb0122005c06a8014802f000c0158cbb186a02b40688dbd019e29dc02485df007e015434b854309a2342460f82d514fa10c453987e31c22329c0c482bd008a01bc0018a7d14e6329c434801700da0eb40288022802f000c6de8a7d086200ac65d8c35015a00fc53b80490bbe033c02a854301a21a5c2688e11183e29cc3f18d09031201142808e25004202946e880150f460b8c00b86871c5a055433683110396034c750809902060414455406f9d3e01bc0018a83005629dc3648a7d00da0eb403f8761065603aa037c01500061f8c68481891c2229f4171818b1c9a036a033c6c9020e022a024ca7d000629d42e5809101aa0052015c02b00922a0403380e704ea22aa033ca730b162a0a024c00314e600ac55d858b14f62a0c4268109131e00dc2cd80e7128e03cc05e402b800601f468480f919ea104c0a18dbd1c4a39340338a7d1c1e01045398c3515760bec2c580a7048e29ec6e88a831d3e099416a85f7133a0de4066821b183e012436486c7044e028434b802b00de02cc34e874103562a0474782ad04ee294402b826302ea07c418a811313fa32f4491803f10ae018405a807280cf000c0338a7b1575019e00180f919ea036404885cb01aa329c1338265043629d472684131a1236f416a810100ce1d041568a731576162c6e8805715063a7c321888b13d201843d180db1c22001206cca8101b203ec00180f919ea0a2c132821b14e62aec2c58a83020600f400180f90826342467a86b50d92307c045802b01e21d04708819c81f703640808e4d004203ec539858b00f504060018d0901f233d420981431b7a0a2c132821b0d2e0b5434e8dd1157503ee00180f919ea0a2c132821b082634242fb8abb183e015c01584e481b3000c53d8aba80fb000c53982fb10d203ea013c26704ca15243dd8741055a190c712843102421a5c2688ad1062a0b5c20f80d9020201f43d18923004e036a085c02100f5004600181c303de1eca002c0110009033600880cc80630044018410980220f2201cc0110071034e00880d281bf004406f40978022025a043c011010d003e008800e81b7004406d40e9802203a4543401f8022007a003c011000d011e008804680e7004403941078022043a082c011021901fe008807e8207004408440938022024a07fc011020d03d6008835881e300441a040e78022039a075c01103262a1a03ac01100e9038e00885c281bb004408b40cb80220412062c011143903060088730817f004408140bd802203c205cc011130902ce0088ad2816300443ec40a38022032a050c011018902560088094813f004404f409d80221fe204dc0110b25023e0088584811b00442cb408b802202fa044c011011501e6008807880c70044031406f80220f72036c011016501660088058809b004402640418022010201ec011007900ee008803a80d70044494402d802200b2032c4850023000c0088a7314ee2adc542406199ea342420980c8807f07f45384011950a00443058003059a08e417082b9037e070401f8a83090e023201fc0a10022182c00182cd00de29d411c82e1057207040308a7d103629fc49e803f116e278c032801114fe01bc53a80030c1608e417085a5059a075417a806b0142278c15c81c100c229f449e881b01d600fc45b808904d60cdc036817280cb019404288070a4e0b92044c13501fd01860088061000501be0088a850c160b840c2406d837e29f4050831d0b010196050804304ba157c04e406180860b3411c8a9f150a026c13588e501ea06fc24980b880b7042c53a89e30e4a04b4032838f0276289a013c1e510ae286c0374011950a000c53980110ec9005e67a80bd01822912008ca73002202245424011807e29f454e8a7b14ea02844f18a7f127a206c12488b700b6000c54280a30b56029c00b84870ab60d2c00882c303b2017c33f40178bca29fc00180a3007e29f453a8a85153a29ec05089e3127a206c124805b1506017c0ec802700d9004653f82310142004400b83b901ba1e1c2c6405b8d8e29fa009cdd319ea32ec0058e2500c2023c17f811900b60a34009409d8afe20840ac406d863a02c201fc003014200fc0018a7301462a141b8844a8013083404e806d0011028611880a081af038c06b8a7c81432a04542847b01422a1430540bb89c6262c05d839881ff04e438180fe81333a3c540820d0422026400440c18182119a089ce2513fa1d62022c501008903560b582db12c62202014cdd11216393453d8dbd05aa00dc014407b9d1a248c17e8e9f15062a0474684ef00f501c67128dd105d601f402d807080df) (ReplayFast.packedGroup 5 0x145408001001a2a0c07a80a7007a001c53d845b012e0cc425481cd01d900360068a7b150a156c0038001000a2a0407f80a5003e17b407a845b12020d2c04f886911560764041804b0586122405d400d8006001c08d84a8800f29f40028a81000203c401d807511550006364800d14ea013400280e9002e29ec0028a810116027c026809d005a023400884af14e60294000806b127a030447e86268003000c026802d000a2a0404e8a73002e29ec00880a51ba6022c04f8001011a004c0158cbb04b2019467a82710436104c684800d14ea329c13383d30e820ab417f8a770bbe1f8c61a805306ea08cc7468a851c22144c07b800714e6116c53d40079c9a222c18a8c1f08ce031c06b89231202003c0608a0f10d215fc00e811100b6286c003401780060014540808b013e0894408804d013a00b404680131d4200442578065001a00ac53b8a750bbe29cc3f18413186a014c65d825919ea09c410d8d09194e099c1e98741055a0bfc16a80670e2e05e42f680170862270c1bc845f1c9a384460f8467014a374401140179502278c53e806b127a061c00c80a3039d004e0028a810026003453a8011002e0014540881b013626a404a401794fa0014540804d005a29cc05286c900bd004e53d81030d92022a008c02d115600ac53b800515022a0c032800d14ea177c2098c3500a632ec67a827104363424653826707a61d041568811013e040c13a80111ba629f4708851300260084726807a80230014540809b134a0252006c00305b600b40268005150229cc257809301960034020806b127a222c31380a110d2118403c809f1082030411285f311fa029c05489c3083a03840e6400d80060014540802d14e62a1453e800d1506057400b80df14f6030c5418a7b0ab608cc053845b0bda0d2c00881ef084e12241b5842f0175005e0068ea11506384453e802b197609640328cf504e2086c2098d09186a02b43a082ad05fe36f42688a731c9a00b402680051502029453d8dd100ae0b5432180db0f46018416f803f195202dc0bb400d8006384453e806505b600145408093019600ac65d825919ea09c410d84131a1230d40568741055a0bfc6de84d114e63934016804d001a29ec6e98643002e03dc43486b50d92210402f8113014a01ea00bc00315420394278400d800a2a040168103115500163e68017150a001400686c70d9217dc0158cbb007e00dc018804319ea09c401987bb0016038c7478dbd0d2e00e4260806909a22a0c2028ea100c200d40144039997633d4005827100661eec34b8e8f007e30d45398e4d01de134402285cb1c1e00e2022c003197633d400582710066))) (q (ReplayFast.packedGroup 3 0x3a345408009000629f4048802b0d6a29cc5428869000e00040028a8114ee029407f83ad018a0b34012804f14ea278c043400985d603dc18a81d101ae248c00486870039003e03b8a8301fa03d407b810a801b00bc012834e800f29cc007801b000600040028a8114f6003454180f508b600ac53b80a7000e004c4e18043082600f4379808919ea342406e8e111d3e36f43f18dd31d1a1ad44558e4d183e30d40828010801f21a400740138006342400080051502003454180dd1c2203d40158a771d3e36f43f180071ba63a34112809f10d2003c00d82950d6a22ac7268c1f186a00540828cf5002332a4013400f8006) (q (ReplayFast.packedGroup 2 0x1b24001802b1976005467a827104363424209800b000e00040028a81150a1ad43638e4d183e29cc61a803f01c6027401987e3019229f47088741055a0bfc1ba800d001e000c542802b1976005467a84131a121ad460f8c3514e61f8c53e800d006600fc064827104361d04156800b05fe0dd47088e4d000a) (ReplayFast.packedGroup 0 0x53f8a85000600044058a728003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400000020000040000048000000000000000480100008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400000020000040000048000000000000000480100008a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400000020000040000048000000000000000480100008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 76, 87, 90, 155, 158, 182, 205, 234, 250] 0x4000400000020000040000048000000000000000480100008a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

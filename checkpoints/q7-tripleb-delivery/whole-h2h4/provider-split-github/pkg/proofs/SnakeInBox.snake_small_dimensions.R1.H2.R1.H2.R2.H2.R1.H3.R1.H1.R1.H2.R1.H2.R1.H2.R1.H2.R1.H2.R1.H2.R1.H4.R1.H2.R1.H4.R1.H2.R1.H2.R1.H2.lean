import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c234467891)) (.fork (leaf 0xf21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x112a23)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c631461883)) (.fork (leaf 0xe619431843) (leaf 0x121892))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742a84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16228448889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10915f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1322240c809)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ce19c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf616c2984b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10e1e9)) (.fork (leaf 0x11318f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b43584d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10613d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619c32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d2394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22844c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x72064)) (.fork (leaf 0x1ca2d452825) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0xee1a433827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3284d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x107147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c63847)) (.fork (leaf 0xea1b432825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108177) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842c851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de37c6784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1722dc54839)) (.fork (leaf 0xf616c2581b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1111a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10a133) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a224447889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544a855)) (.fork (leaf 0xda1942682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac678cb)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e234467891)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2b45288d) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x6604c)) (.fork (leaf 0x16a2b452825) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x104147) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x105177) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4b81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d452895) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235462855)) (.fork (leaf 0xfa1b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10a13d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0xce19431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de39c678c7)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d459895) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101bf)) (.fork (leaf 0x10218428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844f891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1a432825) (leaf 0x123816))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10615f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631461883)) (.fork (leaf 0xd619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c234467851)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10716d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1a433847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10a131) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x101147) (leaf 0x10ea1b)) (.fork (leaf 0x1422744c821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10314b) (leaf 0x15222414809)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f897) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0xb614c2581b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61b43582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xea1b432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3b4758e3)) (.fork (leaf 0x12223c46889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10813d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459833) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045f8b9)) (.fork (leaf 0xe619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239462865)) (.fork (leaf 0x14622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be35c678c7)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13623445883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1822f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d4598a5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10a177) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0x1021842c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3785f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b62744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd219c32863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433849) (leaf 0x128820))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c6985b)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1a433847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x105147) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14227448821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x106a0b) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc33847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d639471863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x108133) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b43282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102151) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8a1)) (.fork (leaf 0xce19431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c32829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39462865)) (.fork (leaf 0x14624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x13623c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2d459895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc21742d84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x11218f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f470881)) (.fork (leaf 0x15629c51883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432825) (leaf 0x124898))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43b859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1141bf)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744888d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d639c718c3)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224446889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59893) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1be36c6b8d3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103e1cf83a505c910367eb8fe686c30d8471a440b86c238ca204c3611c61101e1b08e2e88030d8471642fb85f635221fec2fb1a8d0fde17d8d4487df0bec6a143eb85f6350218ac3151a750f8e18a8d3887bb0c5469b43d9862a34d21ebc3151a650c7e18f8d1c87a70c7c68d43d1863e34621e7c31f1a2d0ede18f8d14876b002c68643ad866232da1cec33119690e3e1988cb2871b0cc4658438b83123252195c32b19090e061958c82865b0cb463b4335865a31d2189cc67066a0c4c62c436b866a3152190cb37064102c659b80b080cb2cdc0324049966601221b4cacb0cc61f9a1b3c43308410d9638e871f16a9020e04182e086c7048c59d43619c520004715433d83fa2cfa19dc9e713d20b8a19ccb1914a900be5a28371005e0de2199cb3d0f2a2f243c9432f991a323c192c66516810c7e68882ed1a250c566978d31030b061459f430d9a3e2e34690430b9a963534180c1b7167d0bee69e82f11a7d044e67e8cfb170e3342085cce50216339a005c00b19ee3394673818b00160c5c1988cf70226329c65b8cc900160cc40c48cf7022633e466e8cdf19a2331465a83391949062e65d8b831979044e6738ce5193a2de464f400b8676044c1988cb9062e32ac1978c9b0656322c0c5830106160c3418a82fb00163f947f18c1a8017002c61442fb85f630da18ac31f18810c3618a8c4e86170c3462f4301860231ba0c5c32518f9044e198831703120cac1968ccd199e32ec65e8cb7194e32a464e8c9f192e321463b811306260c2c62b8c5918a6311c0c58c448227319c6308c6302260cca19dc331062e06246708ce319a20cdc6648cb719520ce664a8c8d16ea323a19bccd119762dfc65e4335866a310c1748c44866b0c2c62343338dda2cea198ccad05de32ba18bc189065e32620c4c33106660c5c189830b18d231ac6318c5718b2314c623818918890cce1968c7886630cac643432f865e0cb41928c7a865f0cac644432d98e2000c639432b98fe0bac640432586020c5c6364301861a0c0462e430d862a0c346264315863e0c5461f431f863e0c947f18fe118310c960058c26863f0bec61a431786020c4c62d4301861a0c04625430d862a0c3461e4315862a0c5c7f08fdf182d0c5e0058c24862b0bec619431386020c2c6244301861a0c0461d430d861a0c4c7ef8fdd18290c4e0058c22861b0bec618430b860230e4185830d1fb63f64608430d8016307a185c2fb18590c06180830b1fba3f6c609430b80163082180cc2f05f72cdc615400b96663072004c009178e002a17cc009178a002a17bc0091786002a17ac0091782002a179c0091772002a003c0091746002a002c00516ca001a178c00516c6001a177c00516c2001a001c00516be001a000c00116ba000a176c00116b6000a175c00116b2000a174c00116ae000a173cb39166a2d42172cb3716662d3a171cb3516722d32170cb33166e2d2a16fc00b1662002216ec00b165e002216dcb2b00150b66584800a85af2c1400542cf9606002a160c9bd00150afe45e8006855b22ec00342ab9172001a146c8b7000d0a2645a8006850b22cc00342839162001a140c8af000d09fe456800684fb22ac00342799102000a13bc87f000509d643e800284e321ec001426f90e6002a136c76d000d09563b5800684831da4003423f8ece001a11ec765000d08ee3b1800684731d7c00342378eb6001a11ac72f000508663968002842b1a2400341f98d0e001a0fbc685000d07d6341800683e71a0400341f18cfe001a0f7c649000507a6322800683c7190c00341dd8c82001a0edc63f000d072e31e8006838718ec00341c18c72001a0dec637000d065e31a8006832b18cc00341938c2a000a0c8c6130005063e3088002831b1834001418b8c16000a0c4c6090005061e0038607000905c60038605000905be0038603000905b60038601000905ae00385ff000905a600385fd0009059e00185fb0001058e00185f90001056600185f70001055e00185f50001055600185f30001054e00185f1000105462f58008829f17a4004414d8bc600220a5c5e1001105262dd8008828f16e400441458b6a00220a1c5b3001105062d78008827f16b4004413d8ac2002209dc55d001104de2338008826b11940044131867a0012097c33b0009049e19c800482430cdc0024111866a0012083c33300090406198800481f30cbc00240df865a0012064c2fb0001031e17c8000818b0bd400040c385e20002060c2ef000102fe1728008817b0b8c00440bb85c2002205cc2df001102de16e8008816b065c00240a5832a0012050c193000902760c88004811f063c002408d831a0012045c18b000902260c48004810f061c002408582b20002041c157000102060a9800080fb052c000407b8292000203cc0c7000901de060800480eb02fc0024073817a0012038c0bb000901be05c800480db02dc002406b816a0012034c08b00010166044800080ab021c000404f810a000201ec081000100ee03e8004805f01dc002402d80e20012015c06f000900a60178000804f00ac000402580520002011c027000100860028025000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19843a9cb4110261f823a2c43b16891cbe74d83a71d391cb66e988171ba91cae775896d1dd904465a2837102220dca392c419086e109a390c00505c91c7e70782c91c191c766f08de31ba637546e38ba11b7d1bfe4008b4286eb0dd45a246fd830613aa37dcb4506f22d9c1ba407d80fa01ec19e462b9686093434384eb00de1242031c0630c562cea37cca690ca11bde47a84a5115213a2378c0e90ba20a72102c205167d1bae5628abf16a91b962128baf083d1b3e4b4896516a910b6216844b085113265a186790991185e2a881a10a490b463b8877705c50b2616482d11686219c59d43b585460a4a1cec2a305260e2e119823105c10cde33c870086630fd44b68b46863f1de43bd82e2862f0ba430b431596821f945f087e0861b13ac271810711520c8217dcb411592062639d87dc8217021406382e082132d0c3a788111009002e18686cf05f60c541958d2d063e0e741c5800b03120c5c1988d0d19f6343c65d8337021232f467e86b5191d042664a8ca9021632f465d8cfd19f6327464f81090dbe2cea085ccb7194a32d46658cdd021633ca1c5c38b198a0ed40898cd8873b0ed4089839d19ba33d40058d0e8d9f0c2c6ab430d9ad635a43678d59061a356a367c32b1a520f8c1fe83d386163552195c3d30d9e0e3c67a832b073a337a367cd0b071e33bc6728ce71a1233f45c48cfa871f0cac66d8cd9066e0cb61898cc086570c4c1c58cc686270e3c36786e506560cb436683128dcb0cbc64946cf8402328a366c6cd167631843158c628d9b31840318c628d93386c0038e1c8d8b39540028e568d772d1473183511cc9115e35d8b3b1e36115c78e46bb9e3626ec78e46b3968a1acc7be8a6f1efd1ace59e8f7d0a7e3dfa358cfa70c1e3e92345cfc705f23f221d6cfcf00123f421cec38b19960eb41008317194d0e2e1ce868b065e0e2a345c20119491a2672388a91c911a1e1228b428d0b2d0456486838e861f72340c1790416081233fcb3f041e014c2544201993a02bc64f41fd99f633f4393872305cd022659f81fd0112080233ec2e705de0b9233dcac90f622ada335c90516a919a647688f70c4e199c17388fd16a9199e47d86468ccb2c345358a568cab29cc5328a5a8ca72d043a18b41159221443f1465194ba2fe452b464d8cba1f9a325c7e3168119263a187e28c8f2404173464593a2190e5348a5a8c23184431c42ad855a0a144ff46418d22187430b463f92361964327463d830a02bc3ff82448c771a3c34882e287630ec45a24639918a232c21044ff9ec213fc7b1463794022fc4501463592762d1a319c7db168118c61d983ab05c918be6e98dd510522d02127c24f168518b657789dd155d18564e989d505c5184e3c88b3c8c2310ec5a2460f95b62d020f8cb3b0e0a07c4306c71105cd182e07484530845182656389cb1571181e07c82e48a5b149c2968b528c0b060412246039186232417144f581a22cea031c063167d124627a84f705c9123e06a80d905c10526248848f05c1051e0028149028e0cfa300cb4712822fc44a141f196761c140f887008bff24f45a3450392c2140c4ab45fd9ec228747b1453b8a762d122fdc2cb0bf3067425945f789da2e442734575968615ec2ba82448beb1ca43958b548be71e943d08b548be31e8c3d48b5489fb24b427e45ef92fa25dc17345eb971e080a2f4c9e113be0b8a2f3cd871b3900ce0198b448bc72f2c38545e195de249445285df92c22f544ad45c9928a2d1a2e3c96117ae257a2e2cb3f040e2e442544549846a1522094cb3b059604a22dfcf9105ea3e4a2decb9d0525140e0fa85028b770b0c2ae4599914e2bbc2cc45b982522cea2dbc423176a107a057c0af0cf62cea2dacebf1da516ce79382f31e5116be7d885ae82472cec16581228b63202c5a143298ab60ca22b8c5711f7516be2b88fb887cb0f945a345ad967a1e4411d878e8b132bbc2c445a98d1e193a2cec73f05cd166629189568b23226c4af43e587ca2ea41f3458f94b6303c52c44f99ec213e47b14589914e255a2b9c97916a915c67da82f71f6d15a62b48b3a8adf1f243e382e28a47249c291456d96262cb22b4c70117b21c0a2b3c7c50f860b8a2b0cb1d13ba297a2afc9a912bd157611482908a9308643c74523924a0b8a103c207167d07e60fc823d05cd14863698bd90da1144610a82e68a1b2b845758b548a17257c60089588a070afc173446988d22d1a280c92d0f8a1a6c32744fd92560b8a27dc5db13ba2972057c0af0cfa2d0a26bc2cb0535133e1a3834105c1133659f81830a9a0cf21a5c3530695026604b809915962d1a265c95705022572264cb4315e62002263c2ed0f761cdc39844c38306138a260c7bb09772b2c55844b98f361e8423344b785da1cdc3b88730896b22944ab44b385362e7c14a44b195de243c4ab44a984022cfa252c8f117ea23d2251cab718062aca250c9e313ca0b8a0ddc5cf046206ec148447b919629dc4764479877e2bbc4ab446f934226ac5aa446792ce119a236c43b084211ae1e283c705c111a6224894108cf25ac173434b86960b8204cc0990fb911965a1859b025b02b4122412b825604b41724459921a2444171424b9686093c5c9824a889f02b45798b4288932d1c49e8289128111062c487dc887f105420cc3bd07720b8220ac34d06cd0f0e1e183c105c1) (ReplayFast.packedGroup 6 0x37646f646c59bb237ca359c3eb1b851ac66d68dc28d1736b46e443d787ae367202ec05d1af11a266af8d788cfb01746b945dd9abe35ca2d4c5a70ff63bc22d3c55b0fea3b722adc55b0fca3b222adc4010fc63ae2200c3cf0e3e3a8a1e7c36b0d8a3a321b5c55b06d60f3c2008e3e8ab71a2473c436b8ab60dac3f08e048ab7133c3ef8dee899f116c3ed8dda88b70fac3ea8dc487d70fac3e88dae87d70f5c3a48d9e87af0c2c1f58d88861701741eb8d7480bb0edc1858d608063003c00682e900ba133c01840d5936e116a048c2eb01aa025c113809087570ecc47f8909075619f2231c9270cae0bac3de86750b5111862318460809b118c02645438ab6150a025c55b009516962d385a4864f169c19340a38b4e028a131c5dd04c50c4e1898804865f0c4c675832f0d66340a1dbc313076e1a2c67645bf8b7e1ac23fec7fd0d6120062df880090ef1ff440048759ebe3dba439cf5d1edd21c67af8f6c90df3d747b6486d9e7a3d3a435cf3d1e9921a6785840890cf3b9c77e48619dd23bea42ccee71df5215e75f8ed490833a5c756483d9d323ab241cce991d5d20ce1f78e8286c337e41b0481b9bf60d8240ccdd11bc9202e6e88de6901336946dc400b80163652403c00b1b25201667583b6862720141898cc2900b32fc66b43ad9f7e0eb21fecfbd07590f8e7df8fc287a73ef47e140d381a635f219ac0d31af5002e069800b1afd0cae19a8d6281a720141e983fd07c6034c1958d2a900b0cd46b34803866a35921d6cfc1075915c67d985708d633e8c35848019f421ac23adcf9f0eb51ffe7ce875a8b7f3dec2df47fd9ef216fa366cf770d9916ce7ba86cc88173dcc20544099e321022203cf17080d115e78a85b308ae3c822d9c5b31e591fee76c87f59d8a1f9675a87e39d3e1c7e74486c58d1239d21f7ce4507dd0f7672183dc87b339041ec46bb9c7a0f3a344c4010d761b1471d86891c951b163628e588d771aec73343619c160d821c6ce0907190e0670383808d93380c1b544018fc210043648e010e3e3842364c6c91c3d1f866f587df9bae1f6e6e087d59b561f466cd87499b0a0fae6b883d7861635721dbcd01065d0c2e359830b07d60f5c6918cff076d0c2e1858d4e8d6733a4345ccbf19a508066298200881b314410043ad881a0eb43458fcc875b0eb47ea440d881a1acc3458fca8d670eb47e945bf8b7e3e3c3598f848b7f16fc7cc46cd8d9a3e343598f828d9b16fc7cb440b88163e2c3598f80881716fc7ca44098812115c79244098b663cc2203c40708ae3c8a203c5b31e5d0fde1fb84571e3d0fde2d98f2a87df0fbc1fb86891ca50fde3628e6087df1aec73743dd87ba0fbc3448e5087df1b1472f43dd8d7639b21ecc3d907ba1a2472743dd8d8a39721ecc6bb1cd50f3e1e783d90d1239321ecc6c51cb50f3e35d8e6886c30d841e7871f1c310f3e3648e26871b102c1c6871f1c2d0e363648e24870310241c0871f1c290e063648e2286d7101c1b5871f1c250dae3648e20866b0cd41fb80d31a4e0f7219ac30b1aa50cbe19783ef07b20f3c692432f86163542100c38d04020cbc1c0833506d61b32335c7491681181e4ed873b0f761cc21bcc80f102620544088669113a0b9c31388f10cce19aa17ec001168a0de4017860705f91906168860305c618a4320479580022304451888482b70bb423b816102b5032e17580cb015a02423a3cb3d14d21d1c3ca463f85d618fa302caf316862bd430247cf85d219023e4c001060a11d417e44f5935226dc4da84f5084d15b617681af02fe056a004c0090ad91f1617585a88f532bbc5798af509862d0a280c2eb0a0113ee2ea84fa89bb29945388a5a848b2d0c26c84dd04891e9636a8bcf0db51e8e1498b99052d1e865a087e517a21f8a0ccc2f109ee05e41058165033115262a48b3c8f3320245a14797900a2d0a3c9c7e116811e463ef8b408f1f201c5a1478d90062d0a003c00710f11e2e3cb8b3c87c30f845a347898002221217ac2f515090bde17b8b0a8bcb001445f42f985f21792346c2ef0d191e1e4a18b468f0b24fc5a340b1815e02c23c1c00105f91e064a08b468eff0bcc4e3477d85da056a1efc3df168d0fa61f48b4687cf0f9c5a3476d85d602421b8c37116891dae17480308407080c59f436f86de2d1219fc005067d158e17a856283ff07fc59f41ed83da2cf20f3c1e7167901fe001807e83d707ac59e473185da1cc2124c2491685091e1238b42849b09345a1476986f22d121bbc37716890dce1b98b448ecf1e4c59e47658f1a2cf23acc79516791c2e3c78b3c8e130be4594470780122cb2382c7dd1681047e08f8b3a8e071c1c59d464f85d6193a380c70b167517b63808b3a87a31c2459d438f8e062cea196c7051675062e00485ec808b01145a240d387a2034c682811319f633f468387171676339c6758cd5065a32ec0758cbc81a71d641c78ce719ca062c1c78ce50eb2034c1968cd7197e0e34100832f07020cd4366836b18a22da4629418b99a233540c5832c81a732ec0698cbc8ec73bac2f78eec83cb079459e40e381ce038c1704761908a198c36b44b1914e12c23afcb3f02ee082c103475d88fe0b82092c12516751b363668c64871f0e3c67746b18d623eaa3adc6b11f511d661c78cf0865f0cbc6484201840232823abcb45008200ec1b947559682))) (q (q (ReplayFast.packedGroup 6 0x176c58d87a297730d241a782e0976b1f045798aae976319c44ad43e5968e10dc1f24bad99fa1c5c67d4bab99761a5c65e4ba98baa10525d3c9cb117a280a5d1c87b05c6222c5034b97836a2e3e1618298971b3da47b585fd1ea23d525c5cb3d0c3a21343854b899ec228b47b14b878402260c6b783d697070e841d18b5296ff26a44c6461b8c46186c18b4b7b967e0b0c5bcc18304092dd63d887b9168608ac161829a96e715c43ff85af16c51e363c68be90dfd2dbe18f8a548f671ecc5a04b6190862d02403c88b13f9002e4c1880716de35b45b48b6100152dbe19a800a96d32aac6ac4b679e6627ac79a49839a3e19ac690440d93062cfa100cb67040218842064b67967a2d142068047040127064e08b4496cb3c442238f0e96c73f141d64b618656034a339c6a50ce6193a5afc0cf059629b25aec1ab16b7152c2924b59855227fc3824b5781ba263a01ac1a9006928b65168a2b05cd2d460da81b714ad059610581649303033c4c04b4f95e2277455d45598ab2153452f4b4d80b626bc59d427f855609fc4ac4b4b85c617a43a884b6927724ec5a14b499632274455d4b39851209f44b04b37967a0b8c1688737039500d601a876a83bb06f40ee838e966b1c0c0cb85ec96632bcc5114b2f864a198c1f34b2d8e261c545aa4891968e2244595c6630bfd17265e785c896532c945e688d483e32cec173862703e1014659d870f0cda1c0a019c03300a21daa593c54d0a491f1633987c491ab2d0440888d4964b2d0440887410c95284e4538a12855b189c31482e705c61cec1564b238e26212c36d4307860e267a58ecb3f00be2cfc2ab818303660cf258ac855109a0a540ce8b3c847b1c1411e879292832d044268940933f0c743c14447933e111c5a2499f933e2d1a585cb3b0c4e2c0a584c0390ed52c1e09883fb05c92c160f181db0da12c0e59d86790ad11c6e40b83128aff15fc2be47198e361c645aa4af995f22d0a580c9cb15652be657888e095ef166c2be4af5815a0242049c0a9012526f616189bc80132bac00441f592ae26ac4b081f505cd2bb65798ae78cf2255a571c34f069229ea56fc8870f112b766c0821d1b052b6e6b785dc865f163417c431396821e445ee879282270c4c089832e959f2b245a049ff854627fc5a04acd9cf63a3a562cd810f3e360a1b4c73d109a0da2556cf61145a3d8a555cd810426360a551c67505c52a862d0859b14452a7e2738bab09d52a565a08b3d0552278439e82410eb12a4e59e873d0f3e1d62548c96b0cde2572544cf451ea92a1e1e983fc950b36a46d84a8385960a52540c2d10e6529fe3c782390dfd002653c800894fb156459f435b86b60d541704a7b844a089c1704a7185760a52478c8f117e623ca536c2a3033a0a52524cb4110222782520cec31d9528ee02981fe89e313cc2784a3392c207d44ab4a31854e0a845a947338e661cc2517caf30cf2132411c878e94472ad46078ab2938b203c4e248e19686204447049ff8e862cf24f2c2a3167a0aa43248b4093c32d0415482a30c961cf459e49db8e620b8a4ecc23f0c95271e4e38b3a93af0b9c233889b12c5271e165811e938b20545aa49c39dc63bda049c0930ed9270671b83111c7126fe16589bd836a0a424ddc1c3032a0e3a4d8c0dd087610841a78349071526ae44d8961055623da4cbc997134b119c4ae49a1858a15724cbcbd70ce224da4c7c4370841072e38581cb0eb1261e1688a56930b229c53b88f686630cc417249839f0e15647c444f189e22d4a4c0c2a30bf525fe40982e692db204c3464955859a2d4a4a9c425176210824a6cdb11b8d25163d387649287196c3274511967619e44ae84cb0a221c0a4a0c73d0e0924fe44d82e6927b13c42a384ea9277204c338878e92730004171493788ce0b9c44d8960925b195c327492b81ba10dc212490785222e5c14b490596761c3c33787028a5714ac30b49038cea193a480c663109a1b4a475c2a1056e0a5a092cb3b01d20b2c09241f78e0a07dc32548e5920e240c5aa48cb8a5e2cf43a18a6f1405036e4658b4281af035c06d82e0862322441888b468c8f191c412882711c9191e4108827105220943238b5491cb2414173488d94e6298c52f4795911a1e52470c74f0f31237e4f3833b063e0c5a44bc229117d07b659e81e7171607b20d3c1a705c11dce44488970f111dbe3b9876f05c5237623b847505c123660bf877c91af0dcc5d38376851b280c14689fc91ab1d043c848d3939a273c17148d18eea20fa465c66d102616c45f1878e917f037444048bd9432286c17348bb95922ac22f5cb3f0bd612a245cc77514d229823aec34d01b621f216ac47d0eb90af615e82d516a522de1818782916b00d406d819f0ed505960b281ea916708bc11682e091632d1401c8892915f0c1c3c148ad860a0b840b08483045a22ae0be877c913b123424582e0912b082c10782e491272d14187853906e1221624188838b0e15f2440c2c30546067414e46f98eea1be243fcac713a22ac243ec03703721daa1afc6a30c9d0d761ae835f05c121ee4ec89db05c521e63d88b40900b27643fdc8a10f111fd65a28997088e2d1a3f2cf431ead1f8e7a18f5287ef3cdc78983f68fc33bbc78047df8ab63b823edcec71dc11f567638eda8fa33a8475b47499cee3a2a364ce771d211aee36486ba8e3f) (ReplayFast.packedGroup 6 0x37546e58dbf174236f25f8cac913f921b65a08ac903ed21ae5588bef1571078e0f181c107a121a6434886c8813102443643d9881221aa1c0c38107b10cd619a8d8e81a7034c6c8486d97e221b222bcbf11e950fbe22b8eef1e090f761ee89c107de3a12639c3dd1d012fd61ee8e7e88af115c5fa44079e12101a630c0ed19051a5e075869716752bfe57f85a116851abe07586af1675215642a8b408d5b03ac3568b3a97472b1c5d148899132222254ac16318c1250e0ac89428ffb059c4f386030ffa1e221aac2a315290c1e1aa83b9060d2e7e4878c728f67166c3d94b6795e62d0c2d08bd682cb059459e42a985460aa44ff875896970a8c15489ff0e152ca65948b40945f28bc5a14b15908a2c524d8cb9f13611e564e687948a7714a429c853b167a1dd432848978ba2225a465c529119520164928804933f1edc32d835e90fb0d4c43e46fd8b361bf21abc357133d24860b38b4a8783122c1e046a592421a92282c8ff0c6224245b344ff9ec23d8c27f850491b3122446c403581b200d2004c9b3001104be07c812f09c9235e46b8b44966708ac18088370521027e1928b33013d1a264018688995f0b2442f84b28a03196433b85008f1b1e345a14cad858a2d0a655c7bd0f7632a646788cd05c5329e5778ab8994b26dc4da89a9167603a42124ca38a6a14cc5a94ca195962ad264fcaf315693276243848905c1326e3dc8ab0993303843b64c9781de108264ac1490f05324e39b870499232d043318c8f909a1a124cfc487133d1306783840684d727a4260426984d209ac2104c8d80be1daa645c9d1158e2ae2644c90f1596321e3d88b30990b243c579895c98ef243c63b4c8381de0b82640c62106e131fe22885cb085131f659e861d18251cc639d8730849f2d0c161817d049d31ee1d1876895af2b5c3844c798592241a63bc33b18e531d61148af698e72b2c618c7b1186131c65a582e28903120424182e0910b220c442848105c12fa65a08be90e0921465a088510e862fa45ac4c6f8c320c5a636c453085531ae076876c969705640aa87ad169531a6434886a98bf39cc73d43b198be0ec45a943fb87f61cac5a34c67932a2d1a45cc9c914ee22e2632cef317932fd47818456944f289c7b141239676018409146d98dae2f2436c4c6390be20fa5c6c25505cd0fee77583fb1dd904ce67e8cfb02662eb459d4b639e7e3d147ad887510ee15c45b185af0ffe2b4e5c685b291a72b4c38443b19d360ec474e488991a622243c44c618c2a222c3c44c5f9d3a3a6c1d78b4497673a6c5d98e9c8fc31f841fb4c5d935e316e4ca898c88f7229c23d4c5988662d1a62bc7af0cee24b2623c69b0cae1ebc6234c55834a06a41704c538e8629a44fe494388b2250a5f4cbe90c650d461a88b4498a3049c1724c4f968636f43968c4d9b8e3772340c681167d2cae5658b2a9897138c08384ea8a232d0c59a8a7f0a21312648e892105c5311e49086770c9d0f061e083030682267a095cac9174d03ee01b837081ef03dc07d811102551c766f1871d1b7a371a622cb41159619843194c4385322df4148460995de1822620c30306f530fe170848f0ed514162828b52987b374c5e38dd4974b2d141ba8ba506e530ee2948b448eaf04443ab82e498732fc47a44c378cbe0b9a61ac0af12ad23660d888d898671f04618caf315750c461888b44985f05f43434c2d90be1bfa615c845168130a6516800305c9309e3dc8acb1575308e6118b3e984b2b2c3824b77914a1e225b6cac9157509265a1824d16ee0922512cb3f04062db410245e5944a1792611c05318430b4c19e4c1d95e6307260fc9cb15de2aea60ecbdf168501b61b1806d023d306e7438ea71ce61d2260cc437077e254a352c6a512051ece2d0891f156908ae3d9822b16851836387860c982f2d14187852906e10cb659d832d17a60f4260ac1750ef9304e59e874314d21c2a608c6970dad303601c81a903c9300e20c898e816f02ec05b84a896cf0bc41734b6592da0b9a448cb47159622423fec311168917265a385c90f090cae4c18d6f167e2cf46ad8aab065635dc6c5440d881a1ff2434cb6510d10fde5b38b6507ed102e206840a88af2d9422b48039306200a35dc9c10d750dae4c189c104020dac74843d993820f62267c9830402133c6f943dd93820f72419c9c110650cd64c1833497ff260c195405d8402260c02e40d39306034a2adc2011382260c2ad8eda879f260c4e08201079d1ace4c182010d65116e4c1820108b5169e10089c11306169a200c201130627042008eb68cfb08044c1867c97ef08044c184cf1bd90f5e4c1820107ad0c2e4c1820106150ede4c18201076d044e4c1820102250fae4c1820107d63722404c00b10111f7e4c189c104021f7a43bc40d10ed16fe20685be9003103440046cd881a1b322d9c40d0b6521b65b3886c90d72d9c435440796ca101a204cb651e1a10225facb671e712fc65b38f3a97db1a6434e82e297c71a6434e833a97bf06043be4bdd8a2614ec2c74bd9835e06cc1704bd7830609325eac299170a0a6a5e8c7b90f622d0c1618b75170a0a625e7c71d1b4e36c25e6ca6314ce2d525e3c827104a0b9a5e2cb410f56246e40983149233246448d82e296032bc45638b0097872cf43c58bdf0c252f0674d83ab1d392cae4ca8b2a977f2d1401b88d6977b)) (q (ReplayFast.packedGroup 6 0x26b44c64c6f8c4a0c7c63782e29af32d1421c8d789baf0bbc1734dd195962d026e7cb1918bb231462e4dc98f4a011c6cfcd9f0dad37163d88af1144515fe2c9857e856f0a7c15b82989b87065c3684dbb8cd607aa665c9a91995369614f82b9053136563d787c49b2723fc1734d87853e0ae414a4a71853e29c24c1c8a7130533a64098811138a23f417349c18ae216bc5434983936a1ffe33c8afd17f916a63ff85ae87ef2d1409d84390ed104ee09d83f6840304ec10043f788722d4c09b8428840310e45a98137084503ae6c980eb1b0e33a41fb89c10402260c2d48f0096c736545b14b879b0e03ac5c347d19b261f421b5cd8701d633a41b544cf81d6361c26748579b26215a2dacd930b690176075805c8ab7364c0758d8719d2156a359c0eb1b0e1aca22dc0eb1b0e116a2d3cd931b0e03ac67485a68cfb03ac33e4bf781d6361c5fb43d781d6361c1eb411381d6044a2f3cd870bcd0fae6c380eb07d520266c388088017361c0058da51b751f7e6c98d8701d633a43ef45719b2a15c22d7cd950b5d37066c98eba9b47361c6d14da19b0e36826dccd931d7936be05582469adb2d146b68768920b231448245e38bc61c0a3c3c9b50c5223b2142cb0508ce0b9c14287868dbb1a4c30686dc9b5b08f423443ff87fe0dc25c0c421170210a26b6c4471ad936ae22980e9083d25fe408897e806300e401847618cc621145a286930c1a1b6c3b080471b3f111c1b8477d82c21df2696c1951a592dfe01c80e682e705cc3be4905932a2c843508b7e88032c84350883e83e32cec34989b5120a07c21e7cd871b2603ac1e787d11b2e10025b9cd9510022dca45fca7b117d367668a82ef1459366e534877514ad366668a84e48d8b1cec5f8433994fa153419c44ad8d8a0e02255cac9193502d605a82e482eb12ac25683e082bb05d40ae877c9b2f2ecc7434d959f5a2bfc7d74d939d62364c75889131d65364e5a383bf1d651c766e6871c80db2cec248806d089a364622a84f093b309b44ec4d8f902e09745a141a383462cfa0fcc70503f21e4a6c4c1611155361e6cb822b1b312f3e5a18dbf1b962f3a6c2c0dd087610826bfc5db0ba22ae26becc391eb135ee46088c705c535e6023837081f7111407d4d75943228126b5c4451ad5069e0d681a69ae71d246b8c71f0d75011e3108047167935b602386d29ad700fc1bd4d699ba6096c6ea4d6781ba06741518b749acb0b1407489069ac717545be4d61835e06cc2354cbd88a603442114cbb85c631243c44c598c0623c25d5c929123e243c62c8426861703ac59d8ce5175a0c2a1dbc3b701d732ec65e8bab01d62cea684cdb31b8e34226afcbf51d25357621b80d10849355e3da87b705c50ede1db8113175a339a6aaca5d17f6296a6a9c5670ade34945a14d5188522e142134d4f913a15b26a6c8271a9719743194d49836206e42354d47889610c42114b2b86220c3c5954439885e10e26a2ce9b0c623a726a1c3811bba37c26a0ce9b0a0a3a7269fc0a105c934e669c8aae96572cac5a34cc18ea6330203bc3e100ee0fa269dcb470cc634ea69ec18102b50e0667483808d7733a435d438d99d20e3240dcce910350d866748360879f33a41e7440199d2100269dcb47159617fa69ccbeb157134de55e8b2c98bb1a5462e4ced99da2d1269ac445168d34ce4ee8a7714bd34c616a8d2f8a521492696c7930e0a1b440cb81f89a5722a447b4d29931603c42104cc99682198c6644d27968a0eec21986389a4b0b0c14840e781ce016c3b542f98b0a0be2691c5cf16f93486146826d05cd01a602a80690d0d13be0c184ee9a3f018c19e4d1d9596243c55944bb922a12ea4e3cb3b00c2271a68dc693108a20fa68cc9d50e612a166f0871d0e5a2a1268bc00309213456283850905c9344e5e38b409a232bf433b8bfc96fb2e5c5be89bc9a1f36043d38d829a1b226c4b385c69a173a6c4848e9c9a13377c6d386b0985314246144b8d83962e343ac45318a622d1249bca91126d341e12f824c986f30dc5a34c298a0e30a261bcc3708d1341642a870499632d1c4b38cb09a07005c008846a9a0329f453b84c299ff06dc2dd4cf995962aec67bc7bb0f7a0b8a5a7c7b1169d33d653e850f14b933ce2ab84c299e324a45574cef8c1e161c55b4ced8a7e29a459e4ceb967e0b0c0da84cc99d337fc42a8dfc81a7034c6b78d7699c72d04564870493b721ec4ed4ce196821ee456586630cd621143824cdf8b9a33761dd898e980b27ec60289fc99b7183c2b28ab699b3228431482e299af19e459a410181be04041f34131826204841f34cd586321e0a669c30506e1130e2cd84c28d471a8c35382e2999f08441068b52999b19643274ad196aa2054568879297fb255c5fe8958931326241a88420999726dc4da841f01d22cea5f2ca5f17ca2952017cb4508660c3c0174cc996822b2c42687bb1925331e06e82a30b7b16f414a4cc58f0210f621e8b4499070d0c6414cc395e21ec45648b48998308f41734cbf90be1a4c3814cb985920b0c3c748d19636217c34988d0996f2c6c18f885f196b1a4c41f4cb3924a12d25e1cb3d0c3e2f0a2b9c9710ae532c644785c8978706f45e147cf82ae1f3a21cc43916a5320e21984289743246454a4b03890e12246304987967626d458147cf85a21f3a40cca69130d202e40c880b1ba6) (ReplayFast.packedGroup 6 0x2d0c1148d651676118c2cd8663168a29f430081a3056e2cfc2a38555172216ec16180ef01da1a5c5ea824d0d0e2154152806f1cba223452f853f14ce1dfc5d78413177215f41768ba1028a0b8c0eb8b53031e0dbc1d78c588eff198c5a28bcb1ada306c38787150a0a1434478818f19f118064da8b410cc627445a28c0714ba0d4446188c91cba299c5318cf910962b84575850d0d9e2cb44cd86010efe10cc4728b6a9b77230c6ed4db996821ed40c44d738f56346a685ce291b82342c3a48c3d1ae134164ca88c513521fec682898c881735cc2058f651ece13e479f87e29b5f3b9477b4afb915217da383cafb0e0d03967b280e49b472d0c5bf82e1185308bc6144da19b1e36bc5a14d9592d6257a6c6ce6b069e2b646c682eb0f6e2ee444e8e530e0936363bc8ded063d30a65a182d308c92dce3f487e68f7f1a643df4b639ec230a47b14b4995e62d2243ac45716c63d6427c8f6910ea2dca6a7c46b0dc931be34e815318dd1c063808b3a974308c40098d4e9113055c0b38ba08a37211c28d481b82ae058c44443dd90360f721b0c36107b920ce40d88328ae30d8441943e38ae20f8a1e9c57107a5215e6dc88569aa736e47684d4d9b723b3a19ac3351b45034e0698da2871b37dc1c649f19b1a3682142c285168d27be4f78b4113e235346144313862636ea694c22b1aa532fe48a8dce995b1ee46564659921a19625e8c6af1bf903ee07d8b44969b176c6944a95997e2cea3e7c1530f9d273e0ab8a949287054c4a147fd82c61ff248bc22b17a10abe42a82ae8ce7245c33944838906385a43ec9cf10f9009e32b8d94804b00944db8027169a16da67acced19e90c1e23a830680cb018c032432191520c82729c66b17bd00c60d480308d77394c35d4c2d968619e4616411f91e2261403189b7023d2dfe1a78b7e831306245a04e6b845a08bc5dc48d3933a234a0cfc19f03360b825fbcbf70d752dfe0cf8b7e9cd31b3c4cd894689030f1c2404e678f5620fa732c68700de0932240c46b0902385a6b6cd6d06e939266ee84ac9a1339246844e6383b61e92730ced71dbd133e1dd83668703133c1c044c98ea2132272fcb430ea21eb43cb4d059682198c56c8d049c0f229c7034403883a100a72ec8c911862d042318cf705f6180a34dc69b0d3e0b8a72dc18f05c5396621b841912a537ae337868c8c5f374c6ea862f1bd5395e2f3868a8c170d0c3054e55858a08a44834e539b4e2fda728c3bb19052b0e5868ac31571393e67b8d1c9c9717447254e4d8d2e241a4dcc5b3081626e26ecc9950d2a3762725c2291ac90cae1958da09b833a9c6e048e186762382724ce411bb9052e0a5814316a5391e59f8d6f15560f3a722c433084d2a1e67381128eb72ee458445af9e8a16cc7aa85bf1eca15c4543413999fa04e467d40e58b7e102c2b8875b07c616bc1d6403181ca00c2721c2cb053936260cd8d8897a7333417148e19636326a06dc0db11c20b9a084cbd302112b465688b409c831cb46df4e3f988612cc06c838a927324e46304e3d9ba6191c6ea49c19ba6375412dc25b138138ee3a086329c2f066c70b425d9ba6375461e825d04b61c8271ccb21118a301a71bc4571eb10a7e14f829c9a0b1abc34d869f1a0921f63d6887c9b273a6c74e8d0b1b2538d6313832c943f287c59641c383861b4a719cb3f1ade2aac22d4c1b8cc61c4c4258bca976737045d98c1a9c6303741da4e2f85e20b92606cb3d0a7230326facdf5071934567b08d151ec538b65a280431c1d314601d8c509b17362c6d04c0794b2301c52a4e2b99da274452e41a5834a34f2339c65b0ce538a67528dc08f5f2b2c3de8ab08ce71ebc3394be794b62f9c52f4e278bce36ca712c5e70d611c063368700950f2a1c711c40b1ae71d6c2d747d19ae61f4238fc71f0d761d246a087d09c4339f47474e1f9d4a37047654c0d981a2cf270ecf551d963d1476f8c649c372b1c55d4df19be20e02359ccd1167633945d686b296e716cc5b944bb99ee12ea5b5cb6b1689100e201837096d71da45b583769c333d846ce8f6290fb1d4439840cd80b6033443e46a38d460b8c31483169b771e4c3c888551b75385e1168d88969f2b2c5a74e1585c6267e33a899e9c27277458d8aef184d38463a487d09c1f2d1421d83709c1b223c5034e0b963212ea64dcacb1935382621185b71989381e30187868d072d0456c86829c0b374c6c78dd4995b08ac3d88cad0521380e59d89b50cf21c0a700ce9b11ca3a7256fc61f126f1c443d2489991322b7a468c51705c5146e3e088d08a2f0ba432040f381e60dc2287c50f167d14564da89368a1f145428785190a36145c593489f913e177a6ffc0e9137d37ae4108b54976325ac5d847bf8f7e37aa572cae516a92fa63a18be8934303a44d04d0596820b8c59f87ad0e7634142fd4dfd8d421a544d08b3a8387070c36b442f889a10bc2114dfb9682198c17d4df988ce257a6f9c66303132b640c44b6588ce2d926f7c447132a10826f6c6030ff537ae33b8ccc9bcf111c4ca84228ff7222c4e987fa8cb3222c3fd435f8cb219d41af49c19b1e0b924dcc5bf0eb62702383c9b90e0d24164858904974f05ac0b78741174d35d64478d749bcb32c461b4de3911617226edc88b100937262d0859b15712f2e6e48b448e0305c40b7860d0e022f2c0284dd99952)))) (q (q (ReplayFast.packedGroup 6 0x36c45e78dcd15092fa65a0884d17d11b5e33189950dad34264d488c5114e23b220fc9b7135a109202ac05500b2107a351c6030d451cd60aa873487d70edc4018d771b1636cc1f58d091681206e21b881a9ceb2cfc1028c4b112939c65348a56938f2cec22980e9138d39be5a1885f145d239622d88e497ef36fc5fb4e6d936a19bc4b14add88aa113466744fd89fa2c6455841219b02360c59f8add0241305e5a28433182d2e962078ba490f308ac6928879168539a610780570bd5399e6308a7b1a49397645389b511d914de46e85f6865f14dc1974e53877633c2406caf10cda203271cc2c514f6241a6dcc6eb1b712d762868aba90eb3d4443a4a7f8a5e2d720d3c1a70a5e14924d2ca7f13491aae3558e389c9b124418d84ec807700ec0ff4e43952612a2720c4cb12fd36361648d8c9c7f38fc3dc8b409c7f2d0442186630d0538e642f8e669c5b2ac455c822b16cd113e22786869c2f15bc5584e15863a1ea24aaca69139225526fec5b510b137de0018b889be7035c210465b8cb61a0a4e6cac51a1e0b9a4aac73f143618da15cc2b912a9198633085e68c0327343004bb195fa2ec244fc467113e0b9a6f6c88b18a5377633c8b428f432d0439e875904821e826edc6630d05167645e8a031aea16725edcb8d14050e3e1e88bdb071d32d64238cb4993f1f0464f4217836a085a052c0a505c2017c26642178baa1492090c21705c9037e09080de825b0b4c0964dcf94d227444fe40df81be1392650c7b91941182648786089b770b4c26643fd8f421d640e583fc9b730bdc5aa4c938f6a324a0d8c4591c2902960dc81b08117022c0528a249b1b061419e4d6d96860b4c6634d2d95b634665b48d8a87270e4c67949978396265a45ccb211171289e5138f609a0b18743d24cf988a2108a3b3c9bb03ba1d9a45cc8c5117133a645e88ca998f2d0c2cd8c6d83061a1a277c59b09dd2f5e5a1859b17ad31366268df098b314bc30b4adb8d122b6c4f8433790be0cda250c4a116ed313e4548956983705e427b8a9e8e671d3439941b183620b825f9c9d11865188e6d38db10c462d025e5cad90e76198c42287dc975f37741c64b7395b21cec5b98d18972306641724b8f9026193239ac74b0e6a276a5b2c16b0e82179a58bcb8116752c4618f8e38960b2c6c63b4ad19d52215a380c6970e012a566b8872d168129b606e8a6c93ab03a41658b32935717444d88e3092b708cc070890691f723ec674478388762e02218c431089a10921f1c23304620e2c5dc878283f310640fc43ad87c60eb24a3c95d17e6256a40bc84508011a361c5811a8627205c189450f8d1a2d02066c0cd08d9009e287802691cb12b4720838091ab211418a44079de6101a08dc0cf023522d663085ba9037034463647fb98e63a4a3bfcef5080d1a3633188450479196640d82e68c7f1eac4bf87a08c471a2c684460191162dda2f3c7ab12fe1f9a1fec24108cd0f4e1e983fc8bcb179c35887d08b7f313c6f8457597e62ec22afc6610ce21a3229fc34318d914565a087b5108a37ca209c8b508d9102e4e9865882370a8c0ce8e42804f009c58d811a83f7044c2ee411b968a046c59e85d103f62cf408d8981167d07ee205822b045208cc1188b4116862b6433188d5167619e45dc89b5054603740218b3f033a29b465781fb161622d461f846708d6227423687831152157a205c2a301ba1e8c59f43b59d5235321ceced70fa90d7e1dd81f988662e0208dc11b04522d0c0fc85d114fa009c1af822b153a36ec59f8b3b136a2d0456c8b291a1a14543068b0b0c4e0cb416486970c762c546fd435f8af203a41158b4115b208a45a18b290cc62d14118823317722cf459f8b7f05960e2c2358b150f06332c6f787531a1a22a41738b051a5a23ba0fcc557167d046e0138b1b02360d7c0fc8b410cc62b645a1859b167626d40138a7d0ba22cf45548b13161a2a746dd8463167e2e4401a82c310aa09346fd8e5d0f260b8c4d58d130c8e188c47841f986be009c2e88b410cc62b6459d8679136a0e7442f8a95108a1eac5858d0d03f10e7659e8b3b16822b6433c89b515522a74594839d1136259c4b1439d8cc62cec33c860d16ca2cec4da8b0b0c4e0b24726832c86bf009c59e83b5004e0d7c58b8b110f7e2d0456c8663108a1eac1ce43b596862c6c72543af815a1db21cecb251b721e4c301880f0ff60b8c6378cc108ce226c447894713362b4467485e486bf174459e80e9120e0b2c59f425f9e8e3d547b585b30b7e0f4c20583fc8237155c59f4035833a2e3a013cb3d04be009c5a08ad913a230cc5a18897167d009e59e825f05462d140218a7d0ba22d0421d80dd06be301c3fd81a3076a331c14a823304622d0c1648bb91c5a33b452f89d5004e037421d8d05084600d423640279676261c0138e5a806b046c01a435f81ba0a8c1a88611118a0f141e3842318aa0e7471f8cc70ed60b245a180630236261a12fca7d0ba22cf45a28ac713a20ebc6198b430b3624146dd8b41108a198c3dc8c2719c637ec18a8bed0a7e068c18f8d8d167e18fc1af85470aaa2e4416180af1676091c2ba825704be104a29fcaeb13a22b1c52e883f14ce298c4fa826f1cd21432209c43917010ebe4e885d1167a2d045cf8b4304520ebc2ab8b3e875f0ebc245848d18c2241c1618b3e875f36ec5a089d1173e) (q (ReplayFast.packedGroup 6 0x38a468588ff1d350e765e4839d1de9373653d8b7c8ce315e455745758ce225ac579890f0aea32126c1c9d10cf5102e461840a9b03243c4e88e1a8dff06140c186fe8edf2cf43b7870a804b018c01288ec96f32cfc2a68b78998b1b6c65bc0471689326e48c8c9a979706845934b9b998a1886188837082df2d1c0b4816f08ce243c3c2429390aa21141494335866a36040698bff1ab635645cd8d828b472d0c57985a287972d1c48983ca8a832cf4537854080932cf4310804896e71ed45e547ad8f5a2dca472c8e5168102960528b3e87030f5c1c04c3b921637623f4c7c1196d1a8e18f86a287d71f0c3f4415982b230ea1ebc3d707d5345e0088dcc96cb0f5c68b47a18f422cf2250c18716c9058e0b184a08c7f18fc5a04b49923e2d22637c15718dd381e0a98e069b7736ec59f4e139cd22cfa6b9ce79167d0cde19b8b3a98b30d1462c4ba190be35ca55bc52f1c552ac64878e12922312341168bde86832adc6008ab085570d04155438f871e2cea383c8650e0d1efe48887be933f24444cf48b1801e2e820a1c1431dd51f165a2843311610ade11482b6804317341a6835e803b007400c8120803f008400f81208e370c9456587b10e35193e59f819d16f5020e53d89bc8053031c01480828b431f143278b43015e0b0c2d0868696532ca45a34ce396821d0c67b884d19c53ab659c82e695cf2bf45734d3785e21d8a560cac11a6d34fe1028ea31a7d30be5a182c3185d1676534859c9cb72bbc4b040f181e22d125c9c1cb13b113b62768b9309d10d761ae8cde8a570b542954247909a2d0203ac2351cb501ae03a806b048d1f1e03c8071048d153e18883e086630ca419040f181e2247c4878929167e3dc4297834d168e36345d441439dda0fec19840f1924a249c0788b3d05a20b8c30e874b168103c67568925121e24a448f8c01124e2cfc7598f71069a2d1c2198ba91aa203c45a087c7063e2c6c5a382ed18c20c0c4db80ed01de274459d8f71069a10cc564873b108a2adc64a88a902863dc41a6852f1b19050e59e8ebb056219bc4be850a81e3243c5a3891f1ee224a45d48b3f069a249c49280f105a22cf42978d8c81e3243c5a3891f1ee224a45d4834d01e22d0c59f89251802055475989d1168233dc564873b028608a455b8a3f0a9e213459e852f1b19153e501828d167e0d340fb8b8d0a5e36320a1cb410c0e061439d8ac9168e3dc45d482ed18c20c0c59f82c3036a0d342ea84330532215417d81f7064a2cbc1f08143029a3aec29782b7167e0dc40e682050a8a153c1fb4ebb93a22cf45348bef191e2e3275cc89b11de23fc3b44eb794f60a6275acb3b0c1a0b9c33783d09d672cfc487891f12523dc4294834d168e36345d44eb18baa2d5a757c0d5064e1172756c91f1ee20d344878b47086624a42ea8b809d4f2cf44238c810e15069e023837281e32cfc5a280f11ee224a44878b47123e2ea4492892716063dc41a685d5175203b445488b718c20bb4171854d034e2cf4168861d0e962d026c6c1b50baa2c0c5934b2986060f82540cb4115922ca23a9c75316811fa65a08ac90c0e1cec3f4864a8d6b2d04422883f0d6a0bea529c057095119fe59f82cb0cfd194e59e8b410e861ec442a8653039625fa3a5cb3d109a304a078cb3f1ee203c41a68b448acf04c408084e884372d1c21b809707c103c64878b471252247c5298523124e24946008ea71d5a3dc4581854d042e0cec2b380f10e962a0459e852f168903c64db8f710a9a03a459d867901e206d46c68f710a9a2c0c10b821b16813636306870307a2018c6758d8d0f2e2d04313897e9d5b35442198b449d4f243c5a38929123e3dc45d48b4498771d2c540421b99da30ec7b8420d841a086c1994c3b9d4e2cf461d8c8e9d4f14bc5a24a53923e3dc44878b471252294c0748ba916891d4e32e87529d4b0b1453d829094a73dc4529834d1689294e59d8925121e2d1c494891f124e294c53e8f710baa0ba40aa8641167e2d1459e81b5175214bc581852494a72cec7568ea7167624944878b471252247c7b8892714a60b443c38b3d1d4a2d12753cea71ee2243c5a38929123e3a945a24ea79d4e2d02756c8c90f0d3a9e59e884d0c3a304a752c5d517522c0c53f4e0794ee381a746c9dd1d193a8e102802b0679302e6058a589d4336345cacb9503fd366e4e88d9a993f01dc62883e8991f1d0c564828c976b327c6048bb485630f9c1928c8f1681028e15780a305613a7e5648ab29d332d043dc8b410e86210c4364c95992a0b8274bc9a915de229c48f8a3297df1d0c5648a028fef2fbc3fb864a90eb3e6c43a860885570c743e4428185020aac4774e91863633ca32dc65b16813a3658c8a77118a2f92726c7a50db61b54192844707c125ee7768eeb1092213c4b9423f84aa08fc199497392e625ec5aa455b8f622bc425140eb8ab61f84075872b1d85335672682e485ff0bfc66a4d1787d637c22e3c9a90b8d30d668b85f68b7330d42dc4e8b9dea2f225b0c32516c21c12744c30906f52db63dc8b6c9d0b26b425a4c25984a2d02741cb3f112a0b940bc8a2484a3060c16982509d03018c4764e7f8e862fc273cc20b02ee081273bc32519c5307e564891f183d27660fb89d905cd302e6058a568da7215415186d28bf30a8c2fc4dcd97b23232696c803167e35bc6bb8d2c950b) (ReplayFast.packedGroup 6 0x146c59e402384ae2d1c5a2830f086633b459f828706e20f7c01181c900f201c459e851b049e023203dc1e5051609ec5b8807b0d5a05cc4228ced04ae2d1c5a2830f05ae021c207866b01e6120432b832504e62cfc3dc828703da2cfc28d8183168507b60f68023008e0db4046860f0c96363c1ba87e900023182046cb4708320f82043c08d010e2dc20f2cced167e0a2c13981e502ca29a20f2cb4519da2b243568173108a095c5a3830f05ae1ee458d828b050e09cc20782d9168e0c3c676858713da29a40f281eb181a0db464f892908d6307455d42d985b2363c4fc864a85b31ab40b9884519da095c5a38b45061e0b5c07984810cae2c6c1458273095633b41398257168e2cfc3dc8b1b05160a1c13d83a7008e385c0f2833b0a3633bc57f82d8874f2b2459f88450f722c6c145828704f61ab41ba8c6314720e9a255c9ed14d212ac0f281eb12520db464f42d78ed2111c16b4481998a367a1bacb1b16860b6457f8cdb146e237c2ab81831a3d0b665a18183049903ce5a2844501e50b5e5a28375008e1bec36a417385160a1c2d08b3d0a362d0c59f8761095a168459e8a650e261c543ba8b1b050e095c5a38ced0de232d44318b410dd629ac5aa8b3f0dd21b8c5a2830f0a362d0c423828b0cd61c1432582d71052208c16c860d08661204017800502e6093c172807112ba24a459747619156095c24046f18f722d02352cb3f041e294a2d0c257168e0a1c59f81610b070c1c630416182c215b2256c4ad04ae2d1c14582870b060c1c630458382c21df460e818503022d0c3e08c2c895b12b43dc8b40895b095c5a38b45061e2cf428d8b430eea2c6c147828b050e09ec59f84ad008e10cc60b8c81073e0dda256cb3d108e1dd428d8b3f1686095c14582870e1619ac4558480873f022418385570306318419e8bdf06fe12742744089874a0e7c5a38433061e27746058cf5118a2bbc6778e5300ee320c1728383011112065a3830718c109e632b86a484af0a2c143827b04e6168412b86f11675095e2d0828f05160a1c13d827901de1d845a088450f722cfc2408d890afe3184000814d1562166c0c18c75127a160c25684630fd22f5c6c78257168a39d429c83050aaa0fda443c70f12d637aa3b0cb4104f22d0c5798b430f5621141458287133e30b40c2877d18c200043f4462382e205b40c38afd113d09e6311828f050e16845a0859b11062b2c3dc850f01ba1ab45a280e901de2d043318b3d108e2b7c3b082788c472cf428d8b42895b1ab4590890b1bad0e065c38da70d620edc56d8623168212b41c08e05187a0014090476199262d0213cc99f0c82243423385c9062209e4443876103e220d429d45a199c22cf459f8dd1168203a459d851b1686060c58d82870d5a2b2c3dc8663199a246447085a1194133360748b3b0d5a059c6664dd181d22cec6708b3d02a603bc0ab81550c8133865a2853919c203a459d828b050e1ab41398dd1121e2c6c60e8ca11681374663080011ba233340aa81530d46385e30e804703c933364878b1b0ade385c19d8675199937764ee8ca69baf26544d688c5131930465a181830c5505ce0af817295f7198c6084239967e31643ba8b3c846f08dc11c47e7847609043f342398472192a252c8f5094a2bea6ddcd971c5123fe7478e2911fe3a721a9ce051bad06e659f81b900b636ea19bcb3b136a0cda0d6c1ad06a62c22441c3bb1105375e3968c3d1686000c6b482e49aab27246294d17921e30645a3455f92fe119c2af82e681b3036401b8d1696e32cfc1028b71040d233e33c8afd1d09233646682d11aaa233c60548cd93be233452f4d5585a217a46aa4cf9958a375c0904c638f82318a661c34319f112ee46688cf097532ee3ba83011a4a2cfa619c3010eea2cfc161829a8fff108c4db87fe94b729dc3018a5a978b0b8c4508cba8feb27443fa4acf91362ff2530c7630006050a0a6cb411596198c3c94145817205140a68b52918f34fc0bc82e490f72cf43a18a6909aa0b445ed45c788ce226c48585c69077148c619483790f61fd65648340814f0254053876c8ce329cc53c89c48c5b0d3410b45ed968219745e244d58e8629a414643a7907620dc1a0439b8c1e2b1c57b83bb168d0dce53482a884cb38fc62c8b3c837f2d9c4ab4081923e26a4463869f01022c644c64081963202020d3c01f1781068e59d82c9058637742f6408193ba1a7c5a288c70102030c1a687f5114e26a453b8a610a6213540d340c393ba29dc52a40818fea2d1446388a713522bbc48f82e9031e1dec71589dd034626a4453877b168a063c71587f513ba231c577891f0baa06fc53b877711da23e459e8b3f074e316429783730ed219c40618acf1c3637640e6826518c202041cd41a39d1a34cc53b8b3d19da2cfc47688f903460e9c1b98769132a2d1c1818cc304560e2c3164cc3959e39a42e88dd9168231846618c1f1686245c161817d039a0e6a734c9dd123e2fac5a04dd9852234946ec4e2b868611ea0d3cb4511da23e418b83a7034d2dbe0ab815313ba29dc5b7439b840a0e6c1034acf859603a43bd8907159e35fa338c22b0ce113565a2834d13ba175403186250c522cfc59d81b505963a5c26a85290a6214bc59e88bd17de2d0226acb3f0a9a2c9c26a833c9c372f545cb8dd98592261c5a14beb95de329c5f58aae91ff))) (q (q (ReplayFast.packedGroup 6 0x31aa0c5c59f031527b66808b3e843b2cfc10e89ec907b2cfc1618229036a20f2502cb3f0aae060c46f82d300c22e524f6cb3f05a628ea0b1c1670a46058a4f4c04500861c2a0e0c1c111d926be7b08f631456141c0f88b3d134f2aac59f493f976638a211dc23b04aa18da491cb411992326a48cc8c512460eec633898c8d5f1abc350829086cf004c006841906cd1b7642286630db9240e3d8890f16011d267148dc11b2e1d2247bc5530315238669a8b2891bf2cfc03085570d450c7618e8cf291b7249c5da46439392190a46ac67912b10fce2f78003160d0fb61f983ed199d22be58c8b4e8a4b0d342e68524910f26dc4d78d5080f30d140da807882f705ec27b84e6909729ec69e82e0908f1c4c4258afa907b2cfc5a1854d020d20e642a8843052d17661e985d907591c8e67e8cfb02661c8c6a0482b830e344a324cb41109a1922414ca7d0a9a301a1d7ca7b075d20964878ca08f832cf453483328f672e5419e451793ce0cec4f48516889f2bfc579844e8efb10ec1a18cbc89af067426b476d93a219423b0ca851be91c36690863682bf2cfc0ce815e8de31c544d383d08dd72f6469242bb92d639b214fc2bb053d170669b8142820f2cfc37e84c3020e01ba061c0c31dd514f66df8dc685f30a942e0853d05f11ba621b8df28dcf20e441e8d971d2517761db85dc8dc719e44da870c8dab060c1cf44a1908a198c56c84a08d6b2dfc6a746a3967e060c610467f9216316a32fcd771b1517b65dc843b1be516864878dc880f711dc03d4583812e1db22b7cac90f6514ee1148034873711cc63a436d95de243c55d428f835603a46568b4084bf3d6412f428b8c2a135213dc6c904f50a1e6e58de084f736ec68542738cfe3a0a0f8cd0f19f107ae42d870283cf2d043dc88d482ef02bc122415f82ee082c5b8408f8cae21ea03ac9cb16823a645648ce880df2d0c0c18ea317ae331c03788c68047008c3dc8b40804703a459d89b513a22c6c03a8b43167e060c0af828f05160a1c13d827303e2001404781f101d22cec01189d1163601d459f815f051e0a2c143827b0d5a249c4928c01063e0db40f3885b10c607ac0578005167626d44e88b4303060e6c53e8a7303922dec1e88895158201bc5eb8340873727445a28ab707360d34593439b815e226c328895912ea25bc5e641eb967a29a46478b4083cf03a459d8925124e0c7c58d8d1b1681023e29d80af07362d9c0378d3f0a9a1be459e808f112a20c42e280630ad1023e59e8cf5011e2d141728041041e079a047c08f014207aa1cdcaaf07362aea1b6cb1b198e1fd45a041f181d22cec58d807516862cfc1b6828b050e09ec0f8860d1062216c431856f167626d44e88b1b030602bc1c780630392189c1f884cd14ba0b9c46d8a6714c615cc285456f998e1fd45a0453b9686060c663868715fe2aba1f8c18300c607242668c06873f0e7c59f40758d5a0fc4579853b01d22cec19b885f0ade380c3148c2d1636249c492852300ea1ad22b7cb3b10be19e44da85108803211c20041c1838223da29dc287051e057c1f880e916762c6c29d87f5168114ee1cd8b41108a118c3f48505924a12b658d8bf288031dd420044ab908a1fa2240c8450bd90fc63d58b40874f2cfc0bf839f8aae0cf21bfc72b14810db61b68b3f050e09ec58d8c2b16821ee456487f51502192c4128bd686eb344c319436d8e822d0217ecb410f72192a16cc2130f3e2cf216bceeb07e23bb20afc15f1681095e4da8984841b197c44341ed94fa29520f2c20d199e2d4c10f833282bf1ee40af41c980c629f419e4173940a2f8450041659b4e23920b0c77910f9057e07680ef163622743fa412791962d12079c30916d5030e4b98eec804703b401180ef11b9023630180c2811335a43908c3c810f2afc5708a2280472d14011835105160a1c076834d17722c6c0438b3d1b35021e3be817f167d008e01180e9167501ee0af8c1480e314a4593404799da14a452e4023808e230c464802305da0b8c2318b408047095c5a38b1b01ba008c02388c9118615bc03889b504e61ab41458b45167e022421980ef17f20c3c20c8c61115e22a45948077064a01ec29d876909020bf438781650a0a1dd447786e7107d01ee4f4833b0a46240a038c07d1682118c19d4047808e1ee45a040478d5a0a1c12b80dd00462cfc03d807101de2c6c0438b47163601f45a2830f086614ec1b880470ed200bc418882b10be2d0c04684191b122d043a5408d936a2d1c21983e91c9a01dc09387110e1e1b9c7178505127e23d2043c0871a362d02044c8451681021e1438775063e2cf4000816118c101f63078587068101c612b8b4701de2d1421989e913ce01c42318b4080f7118c5a04071968a1a8c3208b3d008e224a011cb4102e62c6c12b8b47051e0a2c143827b0d5a1ee44228b3f00462d14187807901ba10cc04387750a362d0c0468257168e2d14219828b051e2cfc03c830f108a1ee458d828704f6195c0388d89115605f4335870b17163a9c023833b19ea127446b807d011201ea046ccc509020e7c46b408784ae2cfc1438b3d02c201c203dc37f09d101e629485510a4901c62c18b46804733b459f88450f7205cc12b8b4705160a1c13d86ad168a0c3c0798481064a195c16b81e50cd6021c207807b0046183c3258d8f08660dc402381c906ea) (ReplayFast.packedGroup 6 0xc3c2c383e089c3136c270813094ab0d4453b8a548703339c0898da71b62371c5a08b3b0702392409c825c992726a448c4c738d6235c47398b451c22069c1e74c6d96860b4c6364c6f921e2aea29ecb411b4e1ec46d8853c8a7f0eec219853e98d738446b48e05141d1f461a987d097932f247a24c679b8e0402631c30f06f5316e45181c0825b04b45a14c5794ee342203fc20f00ae01fa626c0891b522a12240c481168130d65a185931a0d30ae2e88250984326d45764bb78bba38946b88e871c221c8c1e74b27836a2c9a573c8a3124a273e4da8ae6918335c400e86ba8bff111c21985fe82af2edc59f81b502ae2d0c59f82c311822d141a685cd11162d1c1dd84330852273c0ab8063099a2d0a5dbc8c302c52a5e73e86c8939f26dc4518a77118623b20abc9cf02ce055c29149e38592217c14849cf9182228c5a2834d1186273c5a38021077610cc59d888715cd230659f81b5176e2a5c4d48e9711462d141a688c1167e278c2e68a77038222f42428b27024e2d025dbcb19183e2d02541c85f19ad1e5e0678a828f1f1e3c506879696ef0d343c14a579ec228a47b14a498a5e1492507cd45168927fe56880bd10ad27c65a282e5081e22fe21d8c208f670c3c1a780fa8eab07ec712471b876a2ddc05ecd971d1d027e06c82e080e701cc05e809e8147187c290409f8146027a2bfc3590aa2085a27ac22b0452382c5a0402b967e06d45bd802b19d50ede5078d988647180c5f24263876e27c46b785dc84c326dc27a8bb70845094607482cb052104c63d98b3e8203369c5a08d4313be1cb46df8e2481af04c408084e48197032c59e8897167d032e065834d15f5032e59f8897167a0d2406b85d11cd61e8c42a8b4119fe0d341a8871b0eaa29f459f8897167a2d04161834901ae174473587a3117e060c1a7846b08760d0c65288eb0b362ee40498c2b08e615fc48780cb13da0c3437e8b3b11520c8c24884f704a2098c0018cc7049a0984057868d1bf11d5659f8897167a17441a480d719fe0d341a886448e3727fc5648a6913a2072c1468a5714062aa44ec425196822b2c42a8aed0f621d545248d0d115230d417340cb8b36032c05682510e3635b245fcb3f0ba20d3453b8e6b0692035c1a78351185a22fc59e4c2d9976190a615cb47061e161c10d4c258f4207dc17388bd1c19308601f88d6982f24a46534c15963a0b825e4cbc914c23bca5fdcb3b19ca2fea606c523194d2fee5d6867c97ef148c5f54bf59c4a2da43584bf38cde36525f8cb4715b21e1219fc30907da0cfa5f0cb43116635b24bcc005178d25d64018bce85ef0bdc4bc897505cd2f161928632976726d45fe4b958bba389247dc8fb12fd269e5a0866315b22fa200fce73168a0ed45bb8bc11d1e007c6b48e7b1c4e3132089c11313e235bc0fd48098d12389c4d38d588ec320243b043618016200c405808906c12e1e005880310162f3c1b0405d960201725bbceab1a992d3e7558d5290af3aac42b4b2f9d52354a373cc730dcd2ca66398e9494772fd4373438d9bbe0e324efcddf1be10cd619a8db681a7034c6da480381a636da005c0d300151a2e5c3868a8d632e1c3584689970e36ca1dbc3b70d110fc61db88028227044c34443d787e22cfa083c107168501be0378b3e82cb0f5c0b248c7918e2cfa425cc5510950ebe00683ae91ab26dc46a407188e201c2012c05f004923966bd8bc48f870f5c47247358f861cd2457cddb168120f64ef8a3a8de320f45a145e38de22cea2e3c915115d0a3e2ea828e8977061c2e3434797f612ea0d1c91f1a2d066e16581a281b30d1c06c415982ce05620aac15518dd056e0cd815a8a330d4428c44438bc62cea0b1c15702c50be622182f8905705547034601921a1802346c16b1055046e07385d102361a341e289b0819b0d342e680cc82a739cc0a94adb9aee00746c54abf8eea0c0465d85bd1d4a2b8c1dc8268950f249c62b476190161d82491c66b17e10d866fa83608ec31d841b0451b96860ee41de841911ba29ec0c0862a82a7146c41981531ab62ffc0698da71b6a0cac542451b82a6356c5ff80d30016202c6d38db482a7054c6b7833482a7002c6d38db5101615c44198de9150a054c58d8de882a72afc0a9851b19ce044c6964153968636fc6e58de1167e2d0456d801d1b162bec073892302aa054c0ab8641150e34b2491c0e7069a17546b78d7717fe356402189d10a5e22fc4918b470606383a3e7c8c90f9d2b6e67281131a592afe55f851b19ce044c56d8b3f1ab2225c0448b40957f2ca42e88b431b7e08a46e58b411bc2007455f8d8a965333940898d2c957f2cfc6b7811b157e35da073c03703660d3c0734b018226200a57dcb1b13a21be23e7c6290f9d2afe6ac8bfe902712145e54089968636f43968286803b381400e8d0f01110836409820c956f381c3018a770bd2295254ac8a71cb529ae79f89f894bb04bc06f836e94a7066c0be820684bf1f8422b825e82b705fc0ad47319682198c612445b88b61cc22c7ce871d1e24fa28cca7d0a32163a520cb41167a323c3294a3b91862dda51cc8ef146f06546e14a0d967e0b240c28ea08b7310ec1a6842283eb07040fa436386c626dc2dc4731952a2fda390cb47088a2b241f08311061e314a099c13302721c840fe40a98e621cec5068a02812b025405483bd044e)) (q (ReplayFast.packedGroup 6 0x5a40b58d92803705c40c38d928033006400d8a0e8f3b03143d4476d8932125c10d47199ce61c6a35ac7b911b620da356c7b90f391a865a1890f15e6269234ecd1904c5185e58d876c8b273d847b18a27171228a438c457d9a262f12292ca831675069e73d81a688cb153423245158aaa04c2232c485032d10563268dc68803164c2be429d963627445cf4249967a210c3a181f7062906861ac881a832f068452440e388e635242004005968a00143498b3b05a61a6434e86150d421ab41248183032e2c6c5648c31173e038c4948523168e067c5bf82ed0ef210cc21f8639180d038e3d58845167a0c543a18b8e800b065c00288450f562c6c5798ac913a220fc0718aba849308a4239859b032e220c5a382490d3a1a645824249832e00142cd847311062d1c3d588450f7e2c6c30b8b04833f018c53e8130832f065c5a2819f168e102c28a8bec833f2d0c0cb86ad0d421a4c59d818300c6166c16986990d3a0eec1af86e506920d3c735844d08aa11941248885113a2b2457b86150b0a160414e8ccf033e1712200c54d0a5214920cbc7b9032d0c5659e877514d21d0c26a8bda853b211459e877514d21d0c26a8bc304df280c6898d4b1719065e5a28845000a2d0c11481830586018c011826f0cc6241440b829d032e2b6420588af0a2a0c542aa87dd19ea2cf461a866b16760a9448886b5089a20ba137c845000a008c5a28b430452166c0c182c30d0e02bc1268e6500c62d1c1dd84331592100426784150dca0d241a7826f15f62cf417c885b113a00f42e2833d112a155418483ed07cd216e0c182c30392008c69383bb0452018c57b8b1b001227442c0883f111a2f9c2e28add031e1de45338b3b0886148c38a48358a8e0512417cccf0b89205e42281b7163620fa38ac7130e2a2b045ae426f895a21140ce81b717b22cf463e8bc304de0bac5348743178e18541464401968a2d1c21983bb0586060c0028063102e10040db8b3d0ebe171414e833d05f2073c44a81c7039a15543ab830912220fb45dc803d07cd1d5659e8d59158a1d52104cca30ac5065e56c82c30306166c3318063049a39944578b3d033a22041048793032e25e444a44ad88e612b2416caef1a391fb66b8827b1d951f463a48eca8f5b083c2e0479d96361fd22ffc2290bfd1be66df8c668c9b1a245b48e268c4b2d141a183a5117d0e36672811316762eb41858b0112ea0e345558b3d1ab21a2466b43d792fe0f5a12dc25b0c6516764e4859c8c2f063c41f4237846e07dc173412783ee049a2ffc2c300460a722f3c7b9163e307a2c3c38d0e5a2eba093c8bd024d0e36713838c85b70b6c572401d9b8e0072002c82d000915be4138b628a9f0d6430b44ad8776161c63a4481802e00545dc81f887af1934173439b9c522d3a0b9c1730c1e153a002c00516361fd213cc34d14a909ce60d8cd4838b0d2445b404d809a0122071c18f0ef2148a002c5d1000903060e981c5040d00162f38845018200145a3866315b21efc205831f0f5a180c1718625106a301c473831519821fb43f58ace800b20d42f380c104f20eec5a2885f16760d7c1a4839b06a20b240318ac9095a249c492831f105204c4506817f0c0e2ee407185230466029c312819d09022a04173800504e50e6e57d8b3c84df192459e40c1906a03020d8cbc10fa103065a182790bce2d14164806307360f5c5a3866315b2102c0c18131036220bc0c78775018106c616485e716860e6c031818302620f5c5a38663108a2d1c56c89d115f6243c55d8651004e0b6c5318a6706222fc4367826f062903063bc831f08b206c44968027167602bc1888b7f1ada2f842ff8e6b01822e021ebc2c90bce2d0c1cd8b4500c610cc1dd818319c204c21cdcafb16790e366df8dc7199a0e32167c79d0ec509e613c828b95922d2213ccb210d42179c5a282c900c62d0c1cd828b13d615bc0ce88c5135222340c183d709161234098818f0ef215646248a67131a368c4c88b3b10c6216c37a827919b22d544ab82cf12bd01de187858700ed15be1cd828b13d62c842f386f916790e6e4828b4685172d0c59082c9118a0a2c0ce883107ad0cce4628b210eea0f5a145cb210d42324c145858707350a2e5648b21108a2cf43ba8a690e8608a45e18c7d066615bc220864903ee195c120828b05cd15be2b7857c87f33bac1fc8eec803b350c00e810087372c843508c93073532d66df8cb5168533e67398cf88e3739ec66d401f9b7e2d0c7398d5f003e1c6c56281011cf50c8e53b832299f3069c47f8ac51c49069e7398b451d1e23fc71481a71c4933d631481b0921b032c23645e78b9a06d45a2890d168e179c1a68023099d179e2428b45069a179c59e852f1795179e5a288450e861dd445c854d090a1bc41a6852500e214bc5e185e6921b12145a2890d167a14bc1a68bca921b2114457483d921a20f2633ce2718cd04861fa812099e71b243a44ca1996e0dda3cec79d0185065e0cb8ca0837b06f40ca876499df102c0d84ce98306155c098452b86b214aa670c831004618e44144ca7994e059266dcb290e3532d66d3894d1969335e6df8dc716862ebc1c6801d199b369c7124cbd864a326a65ac101194f00746a14a5994e6299452c45e7967a29a43ba8845159227445f78c8f0bce19745c64ca1832a1b6a64fcb47061e161c1f44c9b968e) (ReplayFast.packedGroup 6 0x29a45a88b19121a26c43728b43052e26dc68686528aef2cf41688a6903410d7662f80bc83d3317c4ff41bb800a2cec16580cf168e15dc0dd81b50b9e26fc2ae823316860d7414541db83b607a22bbc0051676260459e80cf0f562c644e8828b168611042dd85771d1a2d0c1148b3b05961ed23dbcca910311ed653488c50f6911064e88b19000a260459e8a69036e1942081c0010206215459e8a690e862d1c6238b4511c20b4422086cb16951ed62ac81068d1b1a343ea47ab968e2cec3cd8b448f433d447b48f6b1ec23d8c5568f550a122f223cdc00513022cf453480cf0ba20eec4d880e718561e8c0db81af169624345a186cb159221423c6c5a707dd1aae2eb86aa8eeb19841d6476f90c236bc34e475b914e273a32fcb690cbd1cd60898b6900b91b8e4da8aa30b311a2e439868a8dbb1b3c6dc46898bae1a2236ac5a907a518b67a2862c8d8f138c2cf84f08d8739cc51d46b591422bb2355c3ad1ed21982353c9c30d3b31a4260886f1afa1a2e2eb8f690d130f4c330c5b30b510fbe77983ee8c7f1f8c7b3445788ae21c231bc4571eb518d661c88708c5b30e47ad45eb9dca3be22f2cee310cd002e005880a8baf3e6c43b45b99f3620022d4cf9b0b51049e0938b408adf155c3f440ab96e202aa0b9c63702e50ede57f83b6840717ac1014525801a1d6a283c7b7117d12ee5298b3e80ef01dc5a3428b8f620a2a254ccb51681128636a8b3e81eb33a459f407381ea01ca1d7c0e1075d122e0b38734838b0ee40e243c9866e1a2a0b6c16d0975036600680d882ab23240aa43b38bb6262219bc2630d110c763e383de81a30344275431587662d12167cb4713d6237403e83bd04350af61de8af484e711c42a6862c84cb060c54f84f30aae24f41d083a5057a3042124c55704e507c61a981f11a82179202ec05d1b15038e2da8860800b1ab4002889701c62d0c3d5828a8473122c18e41b18a72318a0b8c507145614240d8411b9ba63754702856e81c71ab4002889701c61ab45a2811b0009038e3718b3a819b05a47144005800a2bec59e408b97f223ba03ac7630f360b3a002c0050b9a1ab2002c005090a1ab2002cb4501c61ab45a2807504ca022c59d8005019a1ed44158cee819b01d40028b3d14d21d0c4218ad913921dd434e4005968a0d3459e8a690e86210c0458b3b00ea09944da899f15b210ec066854d0eea130c37e89e9115208e40b887b5121e2fcc301831514860014476417180ea2b6459e8743168a0d3453480cd0a9a1bf421d88430eea27a411c8171034108e65a28529094e0dc20b8c88f145627ea03acb4501c61ab40668005168a2cf43a18ac907920d345348843066e30141888171047227a40e580751c1d05c65a28ac9167a29a419b87430792301442184a104ea09243db817084932b245a28b3d066e1d0c1e482488943022c59d8a771cb90f265a383bb08761ee45b08c9a866f03345a38ac907762cf43a18843168a10ec2a687b90eea1bf45348b61039607dc64d8a2d13a205ca130c9b511e9022e04580e3168906860e581f70f420b9a045c08b167a38fa0b8cd57031a1dba045c6ad0116225c06640e388ca1ab2045c08b0d59034657f8c4f09d9022e0da8b470776068459e80cd168a008445c808a819b03342e686ac819b2d0c071833701a203342328b44819b2d0c071833701a2033459d84a90d261282068caf31049033606684651689033659e874310861534068833715b22d0c5a2843b069a1dd453481cb02e203345a188430e8612ec31f40cd96ee098406689131a9205fc68682e71526289219bc0e316860f2459d833707922d1c254846516890cde35a86290d4e0cda254cb3b1686038c59e84a9069a2d12254c8430eea1aac06e8cde87932d1c21b80e3168603441e484a9069a2d12254cb8119ba0efc5da43c996861eac14540e39686038c59d84a907922d12254c69309432d1c56c8b3b10be19e44da852508861afc36186c709421b74233863487932c84356834d01ba337a071c0e3168905c60b8866081c7034459085d716862ddc2dc89b70d5a008423283c901c628fc5a38b3d14a2292c56c8d0d10861d0c0e5866106290cce0a187e08407080c254818505921e32117c8a9116d08b65a18183185102ae512820714fa3a02045cb45090a153426186fd0b36060c62585cf135222a41698183167a15344628c2301160ccc17288ed05de02ac52188b3167a210c117822d069601c45648314916735b43d5828a8fd32d0c36a806f00be22ca33bc67712ad05ce0b98a0283d307a43b246e3936a1a4c23187b9108a2d0c7378af30cf2217c3f4893b0dc624944f388a111860b9c4b182890f11241623a88dd14f6113a473c3431c891b8e31387110dc5236e21983bb099e107c71548bf8d32250a457cb430b36060c4598cc7020e01bc44e803d01ad03ce5a2843301e522166b78e470d76374c6ea81871c22209c6c9488391e223d445489ec87031c9c1c042499392092234ec1cb184918b6294862c8b2728440e04365944e295c1b285928c9b2d8c7b244cd80c6133200ec3f11aee1a7433e864d0039220671e8d708c6b223c31a47238e461aea42dc72704b902f659780bd169d1c9e67e872719f520be2ee86f890373a1c639405380a61712256c5d10959205e73e8e8f127d1a360b48e10830f37543468dd282d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1421d8043007632245a1890f15962e640db81b5167a060c2fc803b167a102c10e88c919ee324210ecb3d14d21d0c0028b9901ba010c01d8c891686176c5868b1303062d1421d890f159606d40d981b70caa19143298a7d0882215413382a90c22087459d89b50966129c24f802c8c2332242058c1115fe31f472745f984d61ebc69c83411b921944301822b14de2f9453e87a9182222a401683050ffa2f6467b844f0f9e2cea259c4e909d622a425945b18aaa13c201dc1b7036a2cf4021803b163227443fa8cab1ce1150648f8b1913ba2faa049c0af0a8100ee5a381b5036606bc0db8b3d01ba00ec72c85db13a229a4328403b835e06cc5a3841901ba06dc0da8b3d007629dc534864309f6184201dc1af03662d1c20c80dd168a11145cc81b7036a2cf42d88043012600ec46188c919ee1fd201dc03b13a116c63a18ac913a229a44fe8a03051a194418885db194a36145dc809707ce0f5c1158a9b154a20e42c18b8d015e25f44ae43d7968e2d1420c89d1167a29a432885db1b0a1d0c06e8ac907862ef457183d716850cc65798676807f1944534403b812606d40db8b3d1ce100b65a2803f06de00b401d4093967a024c53441e5838225644b985ef103a2782068c6c709d9024e59e8005036e2e645a381af036610645a285db1b0a03743728bb9061e086c04b83e51592024c6008aa5026a16341a48445194a14640688183057a2b8c0488567177a23ac057835507e6167c06a84f108be0cc427640d1800a06d40d781b3168e10645a2844501ba0ecc0218c0f036e176c6c28519167a2e643728bb9061e086c04b83e51592024c4928aa51bd23bfc7a884f90ba604d42c6858b05d62c4c6ac8bff1b4e034c7618ed702a639cc5a18dbd011237d436185b5062a1cdc25b818501a22e640db811d08aa07940ff40d199ca044c6d885bf0e3239ec06843f389c613ac45484f707e6256218ac641167903462f285b0812704d42c6858b000a2d1422285db194a03741d98043061e321c5a1818315c602440498bbd11d602bc32d8a6f146a17e45a280d1092213c401f814f06de138c18a8d2a8cb72d1428c80d109ee124424d803f06de00b462881fe8bf3151c2aa8a308ba72cf46078b45168e2c4c6ac8bff1b4e034c7618ed702a639cc59d8ce715ea044c5a18dbd011236c46fa85bf0d861c6473d85b50bca29a42d8c7b1167a19546d38e871d863b5c7b88d591ade07ec67c8ecb1dbe17ac26084090d1638dc63287431dda25ec0e58b250bdd150624880d08a2f175c3ba45118b520eb2261c22b14f6385451144b395fe2582236ce3708121a2a220c7a304562b8c53d8a230f3a1082151c4630a2d03966be8f690b6621846328c691e8a115c7aa80e48343215415181a08827197c13143c390aa0a8c5c942879ee216ca10ccdbf043104f609e8540843325d456d828683772474467419b836a06dc605416d90ba15ca081c85d10ca2d52067c9d3100d032e3b3897e80872d140dd80050786010c4c18b43058608a406783c3000a06ec0218983033a2d0c06582291a463a3459e40cf8ba2310a021c00500862d0c161822902060f0c0dd89b5000a010c5a182290586331c05780cb1a4606dc0ce80cf000a010c5a18b190195040e2e88c42819f231459e8a590206242c3a18a691052301c32d84c314f222a4329895e81970b0c2e880dd019616ec3c181b308d9010e0dd83c3019e242c0218c5c819f06ec33c83c3019e26d400285d101ba1adc0b680cf0ba203741e18413008606ec0d781b308da2ee417587cf18ed05b62dd89e310f22c2c3504043800a174c2598b3d033a38c406e85d309662cf400283c3019e104c0dd816d136a17e422081bb000a06741518caf0bf208cc118822b0ce6242c2e9853b008619e44c58bb90cc6066c59a851100c625fc61f85b100022a2c17182190f21104e0028b3d054606740dd89ab01ba38c41e38caf04622ee42098063130d1ade2bd89b08967269c1e1c4b316860f0c44b8b3c878700142598b4304520b0c1e186b716320f0a35bc6b714d223144e88b508d6f174462141dd83ba26ec3b246a99c8232e22aeca790e0d12ce1e1828a888326d4354842b8c52066a1e1cb47000a174406e8cdd01962d0c2e880dd168e0eec4d880cf03760f0c00285d101ba2d1c1dd89b10f460a8c59e8855036e2b2460986cb10a10f0e4f180050ba203745a383bb13621e8c1518b3d15920f0c42840cb8ba20b0c3c180ca87871adc35f8e02819f1744067429794fa041a08ccb0701360f7a081c9eb1ce1033e00282cb019e06ec3c18103168608b411485bb17b235b408c8d0308760a5a081c103000a26044d38b3c852f2ee4215410381ce001416580cf088215745a18c43052e08ac2598b470f0626041e1810307150d2e2a6834b1a5d11060da8441168e1e6a3c1c1af0462310a32dc993109e2b5a329c65316790f5e59e884d047e072c1eb46538d9e212425c8758837717440dd40b58306166c37e8c4b016915de38c89c28a8b102c59e874315b2196c2bb447b8a8a085a14bc2311362039c2354073854e229c59d80cf0dca1e0c4db847b17722ff403180af193201cc09441bb83762b2c0028b3b019e0b2c14b855d188632b45a1857b168a26c45a44297835e06cc23580051676033c30881b3035e06dc0dd890f0596260459e8b4513a2) (q (ReplayFast.packedGroup 6 0x10c5a2843b01f62d0c0c1800505860374113829b05420054009800d1cce170c2e58d63012a07cc56483410f7601943128343049216546e48b8317561bec2258ca280cb0ef457a8b3b012a025c1758015001a26d43018be514fa0cf4751806501261244033890f09da0c9c2b3832082332d1c565890f0b4209ac7168e6501f103ee3d883411591031601982eb002a004c006800501ba00ec59e80430bb62c647338b4319122d1c21b83bd07662d145d48ac9190e249416880c514ee190a062c04300660054009803b001a00142ed8e67168632245a3843701ba0ef41d98b19168a2ea472c8b3d05d6025c5648c87124a0b4432a87210b1a162c21283e5026a26dc6f48af31dfe21e45868b131ea213e42e980c5146a0c5439b84b702b2061407d867910aa07940fb864b113627144bf86670c4e23c207dc797052a0b3415c80d5127a11742d285a2818b00cc00a80130076003400280430bb6399c5a18de901ba32245a38b19077a2d145d48f511cb20bac59e80971592321c49282d107ca10dc1d98eff09f2174c33c87210b16109409a89b70dd22bcc43c8519062a12dc0ac818507e6053c2d185ab08c20354165823a8067037459e8043006615045778119008600cc5778541000a037401d8b3d0bb621e44168b47086e031469285bd013621545a2801715c629ec04f85ed08460ba401b80e7077e26dc534876b167629dc4538589152a018c0128a330cea0a044618a4d0c062cdc07d41199a72243c4948927124a0b445a38b45175200fa07dc73305cd034606e801715c629ec01b80250ed5031601d80050086176c06e80330a8221e44168b4716862cf449080b116760b2c21b8b45002e039c30582e102fe03141df8927124a2a3465282d1047503160218dc5159102c64538ae7139e1b8c60c882a806700ec59e8043000a00cc5658c89121e2d0c161818301f62d1402180331596243c6448b43000a037401d85db1a4a02cc04d843b16322b8c21080b10b7a0a841538879154234740688011018a1ea429b855509e6080408288d681a310ec06e84230842060c02183cb05c20f340738bbf065204dc06885b1061903ee2d083411c5a1ebc135822b1ac6399407cc60317ca29f46258d3e8167010c06c8557098502c65a28437000a00ec021803319122d0c06e85db0b7a0a841538acb121e21e45508d1d0136349458c8b3d002e2b8c04f82e1084600dc073876b1676018c5df813701a213dc27885550f52198c664894108c622a430183ab04c100ce0198b4480fb0374161807d01370894692407d963a3962035cea3092213aa019cb47086e00ec59e8043000a07cc15482c3030600cc58c891f1a722bfc579806b044a358c03e406b968e10dc04d807c806703740218b4700d6046403582a903060b0c5a380dd00762cf457f8af3006600041a483b905fe2ea4058822b0f7a1eec7328b6705a2180c0f68d3e8163010c3fa40338552060c57f804315e601ac002803b05862cf45a381f300660bb41128c1d0c0a39946218d630b8602c40c18343153e0994124849d1ad502c657f8af30306399459e817b01622bfc5798b3d01f22f942318602816302c40598329061a29f407d417b95e62bfc59e8b3b01f203ea019c2a903062bfc0218af300d6037401d82c3167a0b845dc803314d205ec2ea86510ee21fd411587bd0c56180c2ac417b8086001401d88790fe9046669c83bf124e24945d48b3d05a21944534407d918a01f45f2409b8baa0d2a03ecb4714fa13ac751849118221f1c04d822b00fa0f7a07dcbe51186232467b87f481f3060c53e8c23182101ae00280dd00760aa41618183167a2d1c0f984370bb634942de8879002e2b8c11282a7054209a453d8423013e0efc01980e7136e2cec08c8ac9154203ec5df80d10922126c03540d1826e060c06884eb01f20c842aa8eae80d701ac18e40d1830617dc068859f0b2a080208cc04315e6090c6438aed0cf2183c454894702f604642fb42a980862d0c579833900862d0c5798d83168e037459e85db002e0aa421883bf124e24942f682ed001e1902218cb430086321c56443399632247c69c423b800a037401d85db052a0a841538437076610845d48339047504665a3811909210ce62188d911ab90aa602180050bb62d0c59e8b47086e037401d8b3b0596039c305879705c20a9c150817f1592321c1df8927124a2ddc2188d5d194a10841d982d108aa13c411dc855161a2c4c3d8803b167a1d0c534864513ca072c28c81c911f61bda00bc011002e0d2460141dd967619e43d88af319720b2464386a90fae1f4c0ee421d8eee148a0f9c311061e1d0c5648dce8077087401d81a1167a00ec1158c9083432e6459e8a69036a06dc4e886510bb603745658743051a280c4878bbd10720aa40d081cb171a08ec54d8467188a07cc4a3421d80862cf401d8c89121e08742a08b45087627444628b4303062c645658b99036e06d427a8dc90ca20ce45378c1117322d14595802c862f243c59e86650caa2f7437d86cf0ffa12e4727878b0c520c5c3e586df0dde001a10ec21d13a1024e04880950125087601d821d008620b4115890f15de2b2c6bf80dd0f761ef43018c8916862cf40da8a77185901ce4538a7715de10ec4878b3d00e632942ef8e5d17661bd437081f50d9e207425c800684cf12c40578090843b) (ReplayFast.packedGroup 6 0x3b0c03e818305863a1c0198f51001a27ac6ac8bff1bd23b5c3fa822b0f621ef43dd8d630c0620647b8865116a215644928b33186635bc75182051b9238b47398da71cca028406988c71a2a050c5078219025e21046fa85b51abe21641da89c307b221bc2eb83ad0b5216cc7b48d7d09823bfc20b841b01ae03fc1bb402d80862cf4006803308e22d1c063844503e601f40c182c313d62b2453484950fea19443de87bb0eee148c3018dc90ab21ecc016851b0eda237204cce710eee0262063c7b10fe901f60218b43006601f204ccac91ce21dc427e407d8f621fd2019cb45000a02641618043163203742ed818300fa2b2c0198557001a27ac59e843b0efa03641a18cc312a62cec6a38423121e03244db8c8914f62ef4375883911d632ec15382eb00b21a1c57f84bf0b2a2a445c18b53018e2cf410f8372818f158c29980b398a6222c43d409980fa010c6448b4280fb00cc0028b1901ba176c5a3843712a60ee41de8bd900fa026c04f8b4480fb010c2ed8b1901ba2d1c0198c191686321c564403783060b0c07389048067010c58c8b3d000a00342ed8ac9006608ac54d8aa501ba21e40d781b3036e2ef41b98a690e8621540e5803713d6102c5c58e4e806f29a43a180dd13d62d1c21b8419131e00a43b680970b06314c50180af062209544a385ef07cd00ce59e8a690e862c642ed8033006e0b0c1658b43167601f4494890f15322d1c21b892b124e19e44928ca505a2032c15f828311a901f601b82c31686010c5648c8680772d0c3968dbd1b6216fc38c89c3098235f4439868b0bae26bc1e98e250b5235c42d98e7d0b1e38747b5403780662b2459e8743000a2c6406e85db001a27ac01b8929121e2d1c4c780c700762d1c21b80dd08ee125c24c809900f900ee26a8c5304ee00ec1808134807700344f58ac9167a135400285db163224a406e890f168e263c28f8a690e8604640d781b307ad00de564800501ba176c01b8301052a21545ac8a45149a00cc59e8a6915921d0c00689eb016600cc52689f3100a00ea059c4d513b206f40ed88f0806f00cc59e8a6915921d0c0028b1901ba176c00689eb01b62d1421d80fb008602cc5a2800501ba176c564800d13d62acc23b84750932125401b8b3d03062bfc534874303662f6453d844f107232242a28b3b07fa1a1c4da80af0b2100de6218e6715c600dc70740fb89aa04641e181b3177a29ec57180c90841036e0218ac9190e2d0a059cb3d14d22b243a18005163203742ed800d13d62d1c059800501ba176c564800d167a29a423b849708ea126404c829516b21b2c5a540b389aa04641e181af03662ef46018227021502665a381b317b2106410d4033967a29a458c85db001a27ac5f7847708ea00cc16180991252243c3b685ed168902665a180431592321a019c00d167a29a44f58bef093211d424b8ac9000a03742ed80331252243c10d8b4717b210dc03e4033801a2cf453489eb17de125424c849708ee2b243a18a07000a03742ed80b300862b2400689eb15662bfc59e8a6917de126423a84970e86281c06e85db036e06cc5ec8033030629ec5de883906aa07dc3fb81cb01321a1c173874500b2223c1f040b398860a5442a8b5903ee02cc5228a4d00862c642ed80db1592321a06dcb430076222c1388b4501a22d1a059cb59064a21541aa8b4b03960114173888f0e8a2d1c5a2837107c20ef45dc407d852a0f841928b5880772cf432b82d080672b246438b42801b001459e803b001a010c4e88a6915921d0c501828d1b9e01f40598b4301ba036c07d822b0f7a245c43c8d630066282469c8277026e33da019c03309f609d416840fb93a20d0206dcb3d0076003402189d114d22b243a18a03051a373c03e80b31686001416180dd0bb621e414a811910aa293452289d9037a076c06d8aef0346288a06dc8f31146282c09a8a228167010c4e88ac90e8600143d88dc515e2156c481892904ee360c5a385db16262c3406e84371256306409a83b3136e0b2416182cb14ee2cec1bc80db0b261e6203ec00d15922cf43a18dcf016609dc03e8a6913a200ec00280fb1686052c11587bd19ee245c6b181368297010c564807d13a20d0209bc2d1103206345a540fb808601f44e88ac90f620d02062c2d10ca102ce03e8b3d0076010c4e888bb045634e457f8005159221ac5a182c30306399412687bb0f7a358c07c407d80fa010c4878b45000a03742ed8ac9007632240628b430166349203ec5db163203745a3843700fa24a421289b7001a2b2459e87431b9e09dc54c80050bb600ec06e887914d227441468a03124e0b4407d8b3b02320b0c5a18679019501f60218b19168e00142ed803b1592321c062807d168504d6534829502322d640f782d082330f0c14a40cb8592032c65c40fb87861e5a062c0050086176c01d80dd10f200345648b3d14d227443a1828d1406321c5a185bd10aa0f0c4ec8a4d148a06f40ed88f081270e946b540678f7a2062032c6cd0b521762019c5d50bb62f92009c69f0cfd00364e8800501ba00ec59e804300660034009801505d603145a2843b01f62d0c16182271cce0a6c6b185cb054201942a08beb121e24a44928b4705a2025c0f98af504f22b2439083e516761c941a0858b026a1eec0a58ca318f62ada032c04301f62d0c00282271ac60b0c17581830232))) (q (q (ReplayFast.packedGroup 6 0x3d1431b80650bae0f4c56985a8813f1a5c46d40998ba20d7a04bcc650121025663280911c6e3cfc27c868a81273d1c31b40919e8a18dc03280850d1101d63b180750e7e1f02044c1390e4e1702042cf690bfa1e8203ec4570d5501ce73983ce80cb18d443985fd1ea101660fe86b080a716e47b28064808b1a342e04043869a133a00cc5e51d8600dc34e8ecb138638a400c85c080773bfc34e40379dae179476f85eb0d39003619a8bce800b010c4e88ac9000a00346b38340806704bc079401783aa0dc2002c005002e0b0c00685db14d9005e0218b431912005a016cf55075a3dac330401780862d0c00b87b10fe9005e5a3801700862d0c3d885db1632037460c8b311591005e0218b4319122d0c00b828a8053083c0144017968e005c0218b430f622b243fa85db16ae24a459840298596014a00bc01700862d0c3d887f4802f2d0c3d88005001a176c5af8b3b14da0b2400b8b4309921d6c4158522802f2d140218b4319123b0c002800d0bb62d7c59d87b1163229b41648a2f15e624ec6c98e871bd2339458080171ab6044c1b088410b6a200c0448df50cf232e440a880f136a3b5c77f8b0d16260d441a68da71b6216fc38c85e51ce639ec7478e291d963b7c2f584c1081200a47b88b010226200c0448df5168632247618f5114e635bc06181fb18ca00ec71b8f3f09f21a2a014c66911362c2c1734017968a010c58c8b4319122d1c21b87b115e6001400685db14da0b245af8b3b0cf21bfc65c8a2f136a0b340ce8e3101ba303c5868b1306a207cc1a7834d0692005c042810b0832025c3728b0b07ce25fc2f7889b11a9005e5a18c89168e07cc21b80dd005224a449389250dca0b4432a89c505e6035422f845d0652169400b830d14fa1912014c7b116622b2200bc5a3028204fc1f4400d8086005c565802d001a27ac0028c8915de20b44878b4304561ef43dd8d7f058603745be8c43005200cc0148343168900ce3018aef121e15045a2877d167610ec21189b715222cf44f5882d045620e43de8acb00662d1464485410efa27ac416843b08462cec5a18b3d045632ec41c89b7168a10ec4878beb162620b45778a77114e0e142c48a9511ae011418b40338c0221ea014c0050086003401680170a8232245a189eb15962bbc4878d7f105a08ac1618c43035e06cc01480dd17d62c4c59e8cbb10722df45de8ac30f761ef453b88a70c0606845ee8655168a01cc0648bd900b200dc4538a77121e2bbc565882b136a1b8c2ef81f5107a24cc367873d006500de59d8037136e101447681f500c60bc407b8362806f03f40924033903a18ca014c0dd086e300c20c8029194a099a00bcb47008600b400b8351001a27ac59e88c3119233dc01980171186010c4648cf7005a2d1c21b80dd15de00344f583b3077e2acc564403397ee00dc3b8865114d1005e00b8b47005a00344f58b3d0086001453b8be50a3a147c0198b4316fa08ac01bc54115de33c475840338a3e14744f587b115e233c42a08b56802f2d1c00680050bb62c6406e8437002e254c06483bd17b2024437585bd013629ec1ad81051919005e019802d14ee001458c80dd0bb62d1c5a2801700fa2cec72e8063006e1d746e64037967a00b45a385db163229dc01988a7168a00da048cb471632176c59e8b43168a29a4002843701ba254c1de800d01922f6460c80430efa0d0c04f85b7010a26dc0ee8c4280fb037415e80e714f61baa01bc0dd0c8a30b418080d0806700b459e8b431242001458c80dd0bb62d1c00680b116762d140738033137e021421f403380862cf40168a77168624845648645043a3712016c043159200344f58033068200b43de87bb0c0500b603e8b3d006e29a400689eb006600145a881830586010c5648743140600b42ab834104561ec404889251a7238b46e48ea31cca0edc18d88c6812327ac11587bd1886147440c407d80862b2400689eb00662d0c3d88340806f2d140218033001a27ac01b802d00fa2d0c4878d390586060c06c8905167611d423b809f1776155c56585a109ca1ebc1a0822b0d0e3994716848f0876010c02c831b121e09ac5a182c30aae019c1a189f1014209641298c3b0686361421385c308960df41048b5280fb010c644803680cf11442e5818a806f2d1c0168033001a2cf401b88c311922d1467b80d903e60b3a01bcb45168e003423b8037058600b459e8471006627ac5f28b1d0832237404b83e511d2238c04880af0a160fd404a847514f6060c5dd8557068607cc56487210926024c1728067123e37240df84e501420e540ff406788ee11d424788e7070a1bea01bc043168600cc063402d808600b4565807d006600344f58b3d00ce00dc5a2406798a6243c445887f04d61ebc30180d6806f010c0a9800d08e23dc45dd802d159601f44f580330b42060c00282c31d0e35645ff8b3d1bd23b5c644872b121e0d0469c826b0f5e08ac01b86030d0e39947398b3b19ca2f9405789b5022629f44ba84e51ade37d445481fb0d86357c5f9895f1a8212a45688e7b10b23a3c714835d1386026477f890f04d61ebc301840b00cd02660218acb0682243c39584c1081221d46328edf1d963b0449a878901ad019e0338098805b00b45a240d7800a08ac3de8d631031032e3fd81e8805b001406e8b3d005a29a40218ac91e7e2d1c22281f302a6) (ReplayFast.packedGroup 6 0x375412e87cd0e220b3a088cdc91c5a31b473281170d461d7c2e2854705ca073c0e683ed06120dbc08883a9082205141f440899d0e36fc5a18ec319a20224765881704f61aea044cdbf16863b0c7a88cd102a63b7c03e815918ca02240a18d6900e50b3e30c86da81572cfc77682d707f2252c66780aa84f7216c6b840f38ebe17140e780f2849715f4125426795e61ec41334265805a2d1c5a08b45069a175407484330fea0a3c6568b3d0602144c0f98c810e9509661818264840f0b0c1a18433033a036c4498a7b03be2f5200bc64f03a6005a0d6cb3f0586067432781d117a9067e494819e805b00b45a0419f923e2ea202cc1ab0a5e0d342ea8b5b09122c0c07e81ad087d00b66f48cd119ca2cec5d682b907e20b3c4ba8df500b2356c1858337167a2cfc0df82891cfa2ca45c386e713fe2d1c7618cdb029e2d0c6d3819d15560b0c6b78dbf08c63b5c7a889d10fea08ac3dd89170c0602847b8888d04f63b2c0a98edf005a3cfc1038b3b08c61fd43dd860313a222341158ac91686060c4da891f0d2a0ce46e4898d15d62b843438999165a02bc1e88629033e23944fb8a5e840f3bfc03e8c6502b23bac77683f512ee0d4c039402d829e3d4412c8b3b08c61fd43dd8603045627445648b43167e060c6df89b5123e1a5419c8dc9131a2bac5708e650d0e266459680af07a200b403186270f5a081a151cec3168e33cc76581531dbe0f6443785d7075a16a42d98f691afa101c3bf8eeb1dda1f541fa897706a6391a12cceff04b109ee6b78b3f1556060c59d8bad19ca2d142198cd10b1e24fc1a185571c2603d45b8836b0712073c0e68e89138102860ce82c3168a17541a6852f099a36346ec40599d8637a46688ce516762eb415c83f1059e25d46fa8b87168635bc6df8b3f003a1b9c2da818305860bc477f87cf0546118c76b8f5115921fd4534822b0f7633dc29186030ee63724716855916a239cc7328b7b1d4634fc48b8e7b0e36028468a8c4b03a2053c0a18da71ab201644e188c104f63b2c76f8c6504aa3dc42ea820882332cfc161811885e3231459d89b5123e1a544c6899905460ce45758ae113220b3c57f8b43167e060c161884d0fea1d0c534822b0ab22d445ea868716f60cf405781d10be2018c3b286c107a10b3e5798d82805b274459f8aab030635bc59d8bad19ca3b0c668891f06721a547398aeb15c22634679899113323b2c3178b2d02a6391c1e883d90fb6018c203875f073e00b45078e870f190af630e890082e33d847b18aad02e10ae639a8b3e8553270c058869d18ca3d847b189af1dbe28ac35987ec854f0d1453f40a7814e18c20d6c399035906fe5558de9037d0a8632e819881973a1c065429b8eee31f2149c6630e86135456f8374841708ac341419984160c4c0cc4291967e00a45c841bf837e0402141c74f15fa286c53b89c9142501ae59f855900d5004e58c8013050509c632e891a842f2cfc6b782708163130420480b102f60952048c14f18d200dc0488edf1a2a0fec63241b9967e06740dc8b790a9a32740e78216851b13344784289967a2cfc5558d6f16762eb46728d5b1bd233446d3845a83f719b40fd405388ae014a141cacb16322bcc6374281860e09e213ec97f1cbd09e65ce8b1d14f509de6688b3b19ca2eb435842759ade2cfc59d8bad027109c65558b9484cf099c557407d8982095420484f91e7e00b67a2863700fa01942fe85d71ea200b2134cce71b7e33442ee8da71c4a2d0c1c087c280333b0c76b80191ec23d8c5568d150a120bbc11d426798122ad2132c3b906ad09865ec88de84b33b7c0a7815318d213046be8873010a145a048c1531dbe024212ac4c10812094e71b868b0bb601f2100cd5f1d8639ec38d82008493364c11d8e291ad23b2c6b881531c2213040ac846c848738440ac423b9b2629847148ecb13863b7c260821f8812025210ec84d0e861f7210dc3071095083e17d82e2812313040484105820a2cea104cb031379017602e8e271bd204045b28d59037f2aac0df42019d1e00620fdc65d0e1e25b20fac3db004d07be144827d0bbd07b61658bd9052107a621a82a5065d07963dc8699124e118c543892d167602bc6b6410996861ec4578810915f1042e3a988550526042c5ea41dd967e33441f88d6f0826369c6d841bf9b4e395a014c19d005106f62c0840083471a5c34989bc834326dc659418d863e2e820c5c30702b631820bdc4f91e7d05663ed839c82a739842f5414f9dae1792022c407008a1dfa07dcedf0bd61dfc07d414b878a0f1c5ec8c2a82830b8c3018898827f26dc22981f4824b183451081248273334467280d517e904de0b38322826b31843754125943e183202ac055167500fe168803e82330c1c60a4113936a249435a4055938e114c02a40599ab233443aa805882170b2438041058e2238d207fcb4303060b0c2cd8e6481fb0d642ea85b68077176c58c803a81b706741a1805f01de2c22066c0010c75006606d80cd003103ee6be8f691d1616ba03fcadf05cd0106020807e81ef09446b08daa81e707343ab40e786b2037607484530b6d036e05e85e50d3a00dc1bf89c281b31bcc25a863a81af03a429f40d599a22fea068cbc10fbd032677f81f90d3a3b042bb40c7902e3b2a061cb3b05ce3ad4337869718f215a2009c8c513521404009833a8163)) (q (ReplayFast.packedGroup 6 0x18ec05389511111033634b8b450586036c58a89070456033453d410183be07841b84059821a02e459d80590d221a5c0168b1916862d142ed8101022e2d04096cb3d14d2243c5638cb10d2e198c4268743041632ec3a5875903961ae469d8c37111633dc3f34117967e0b0c34b8907168208ac13c8b15019b37ec0664101868610cc0888b4d07720402086c0b900b21a5c5a2802d16320d0c5a185db168e10cc0888b4d0772040659f82790dd501665a2802d16320d0c05c85db00b2182c6d580dd088e24a45a38ac700c2016405c8a05168501865a182c5167e237c2ab8061030606dc0ff8b4101eb2cf4534874b109a2a4c30f8de4819f036c7334075806a18cc0ef81e10e1a25ac053405980b201d45a08b3d158e198c035884d0e86102c04140bf967a29a4563866300d621343a180cf010733dc3ee4075817236fc59d8bad19a2339415c8d6f01aa20246e38b43167e155c02c872b1bd20fc44ba8df5170e00b458c8eff0bb63d445a28aab02021b9c03a8f71010600b42ed80b916862c6402c8b4508662cfc16180f506860e241cc8c8307aa2daa041cec10b6a39cc73d871b10c2020c648822b0359020e1448cf31d9636bc2608409012a3b5c76f4075967e0b0c58e82a7017e121c041400f86860444219821b001e06a407780390a4a16dc1c181b080b32d1401685db16320d0c5a381111dae3b0c6f480b919a20fc46728b3b175a0ae44ba8df5170e3bfc6df8b431ea22cfc6b785570586035458e88091b8e04b45a2802d0bb62c641a18b47022202e45a18059167e0b0c58e8b45168e10cc1a1830f060e0a0408c88dd17b20e9c2b68389022d016602c8ac91681016605c8b43168a00b45a3810d00b23dc459f855700ea2d02096cb3d1ab60a240ce8aab0d4a1a0410d8b411b4e04040a18f3f0dce39f42da8b2919b621644e1812d1ee23274297854e825b006434e836b1c0a345208bc4af0ed10446076836680eb3cfc6ac8dbf16762eb46688ce5057235bc06a88091b8e2d0c59f818305863b5c7618de907e225d46fa8b87005a2c6477f8c0f0bb63d4465386e70b6a13547398e7b0e362ca40a780750006343c00c86bb0d9101d66ac8d6f005a2c6477f8b13161a176c6f48f51187a0aa42e0807506023a8a086cb3f03060b0c2ab8433068606b4327813104f207540e983891881016659d89b514d22cfc1618b1d0306155c5a28b19181e176c528827300b20964675802b036a091c041827900c60e641ca8e6716f22c0c64187a909d22364494866b0e8e072c16c8eb51b3a2ce450040b9817232245a040f98816234206fcd150d4d03163d88e9e817302e45a0407580ea2cf205fc52f1606153a05ccb47168a10cc01685db01722c6430540b9968e274459f8557167626d433c846315921ec45a2843306862bcc0168ab3094624a44928d51169a0e641c28105161a2c4c05f819d01720b0c25040bf968a2cf4534884d0e8607cc1688ca10e1502e659f878f033a2054407897f11f6080c44d821312b225bc15f8bcd16aa19c417a402d805a2d02053cb9b0f0902261a787c480fb0c3c21980e90a72224c1b78ae3014e2ee202dcb4303062dfc096884a805b00b402d890f10fe01ac2058cf680d72cf4426829a80b7016c77f802d121e099c6df8b431596198c3958de91ea233441f8826b10fe2744645822b0f7a3724035802d121e2b2c1338b4513a201f443f406b9d0e102c30182e305d202e407482c5051e3dc40228b3f1ade00a46ad832b0306067455584d71c5a04b400685dd170e39946d386f91dae21546fa8d151c4a1b9c06587fb10b202244828491109601ac27389f90632096a044cf3f18d221bc2eb83ad0b5216cc7b48d7d0982270c1ae88171ae2061c04440b98f7a102c171860315c22bac59d863b0c522cfc59d89b5121e2b2c5a189d11b9208ac1618183033a028448b8687111a215405783d10bc61c4c5968bcd11a5022673981a680fb0d0c5a18dc904562cfc16181830aae0674716806702be399432789171a7e02e42078211039e073406f831b028e10e41bd405b805a26a4487826b00b6102c34d867e80b727441a3404b99ee118c41b404984c22cfa016c02d1681011653480c4805b09940168b47008a2d1459e81f314d21fd43d88b43058a1eec3de822b159227440748433167e060c301865110322d442ac89d51866249461186a3144a170c6bf8dc91c5a016c05f8e65055e231c07c82b3025e24140258543009204f41b7404584ca1fd43d88b43005a08ac6b285cb0b860b146df87bb0f7a2b244e88f7101d22d1c5a284331d8637a466883f1167e35bc0148a05155606740c18b750826003476b8da70a7a21545c38df50c061b0c2da8045167e29a42ac81ac808b356c10b89df0e32053c03e8ec319a20fc43fa87b1167e35bc2098b87168628140068df50d8616d45a38719029e36fc10b87bd0f76180c1158ed71d0e2d145bf818315562b244e884331ea2247c19c841b13523724739844f18da399468a8e7b11fe3b2c0a98edf01e6018c08b810d19ce33ec22d8885054601143ea8f3f0812094c187849111ba0fbc5b584a51212170203eceff0112339c08887b1168628144da8ec319a20fc459f8d6f08262e1c0068df50d8616d45a38719029e3b5c74381830f763d4449285230c7602ac4e1807d18ca3b7c76588171ae2) (ReplayFast.packedGroup 6 0x120421781b91d823b5c7b885b510b236840298539120a0c142488e75097a24f42fb8555028a0c64148405399a20fc44018da7150a37d45a28f3f192234546ad882f019100ee59f8b4500b23d4401680250bb606740748a7105960a541528b4716fe2c642408e39168637a466883f11ade104c4018da7150a37d47618db10b7e1c643b086c30b6a053c01d82731ee20c3c29c872d15e636f42198ed7195a2c541288eff181e3a1c54080c504e224a465286e50766113422a84f1009e171408e810f19ce33ec33e8bf51ae239f440b8e8f1d9608ec0a98edf02f21304055821e809f2d1c56e81c70b1612f41f0804f11b900ee5798b190bb610cc76b80e9181e2cfc0ce82cb00523cfc062892901e2329437283b3089a115427f803b138602ac0bc8142804b00945a040379d0e1aec63580728057198c34b86910c7634a458a8188804b2cec01685db00c2017459e8b191dfe01643958cd107e233945d682b91006356c19b871d001637a46fa83dd0d860c2c7438f51168a2cfc144819d037e39f440b80cb0ff602f443080251d823b2c6d784c1081200ac1398f71012a1f6c73980b88057334402e8d5b06162cf402c8b3b005a176c0308bad19ca0cdc59f81bf051239f46f483f10572200c38e8df51d0e1fec5a28817017a1cac0128ec11d9636bc00583dd0d86032c4308b191dfe13042048c891686369c1618aab033a36fc6078b13161a3d4479f8d7d1ce622143ed809718ca02147b88f45148e293c1a6852f0a9a02847aa828d179636340158053090e2c5470c8365021a398a012c0610e5637a466883f119ca2cec5d682b9100601746ad83370e3a37d402c800b07ba1b0c1858b3d005a176c59f81bf01960a2473e8e870ff6205c05e8861033a2c6477f8f51004a3dc401b8ed71386130420480951dbe3b3473980b8806f2cfc0128f7119a201746ad830b167a016459d802d0bb601845d68ce5066e06fc1448e7d1bd20fc415c88030e3a37d474387fb102e02f46448da700160f7436180cb155635bc6df8b191dfe1cac7a88f3f1ce62214766876f023600da012cb4504e60092030cb411bd233441f88ce516762eb415c880300ba356c19b871d1bea0164761830b167a2cfc0df8719168a3a1c14488171d96054c00583dd0d8616d40a7802d16323bfc0ce8f5100c213e41398f7104aa056473980b880c337a466883f119ca2cec5d682b9100601746ad83370e3a37d402c8ec306162cf459f81bf0e322d1c5a28e870512205c765800b07ba1b0c2da802d16323bfc2ed8f3f1b4e38cc0128f711ce60182068c349069e399a05ccda7168a14e45648b3f155633444428e111b7e3a6c74e816900361ec454083ab05420b9a048cda719a22d0c6de87b10e5a2a0440d402580ba2cf40ce802d168a2c6460784331676118c2ed8a3f148e293c1a6852f179604446c68489193a14941748039004a228417186210d89017659d8b4100ba332423180f880c3054c0a78f5101b9017659f8b4500b2017413984f900c22d04426802d181e2cec3e780b91b7e369c5d68ce51d0e37a46688d6f04ea00747398e7b11fe02445528a9b19ee228476b802d16323bfc7618ecb0bb633446728b3b175a0ae41f888031bd2369c3b08059150a37d436185b51d0e36c40308b41109a303c3e780b91b7e371c6b780d5003e053c7b88f5102a602c40ac8e7304ea26d45a28edf1466319408b83fb1baa1c7a048cb4500ba09cc27c8061168221340168c0f16761f3c05c8ac90e8621b43258ed7022d017601685db00b201845a0884d0e8629a402e8c0f159213545f780911ee23cfc6688ce516762eb415c8da71b621f3c05c8dbf1b8e2c6477f83f1100637a43b08a851bea1b0c76185b51d0e3d445a28d6f04ea035400e8e73003e39ec0a788ff1d96054c06e40b996822b243a187b101a2192a048c0a1017101765a08ac90e862d1459d87cf005a303c4268061045621b43258ed700ba13e413980d1022d017602c806116822b243a1884d0456192c59d802d181e13545348bef13b2189c02e87ef130d01766df861f000609b443689cd1e7e2c645a28b4703e62b8c76b84331dfe33446728bad05720fc44018de91b4e1d845428df50d863b0c2da8e870bb63d446b7805d168229442a680170e95017613a80d500ba3dc438c8091029e3b2c40b8d711ad2381453080de822f36fc7b8802d16323bfc5898b0d19a2339459d8bad05720fc44018de91b4e1d8402c8a851bea1b0c76185b51682018474385db1ea235bc06a84a904ea1c640a78e731cf63a3c47f82491d96061c40e882302a635c470082430161034664387f3096e148a041cac7109a1d0c3318082806f053c6348b3b175a339402c8e87005a176c6f48f51168a33440a9803709823d847b189af155a025428480d081bb00dc058817102b102e61618b3b136a29440da84cd0346072c11f8eb480c32d0c5a08c891bd22cec5d68cd119ca0ae402c8b431ade03544048b410b7e1cb46de8da704ea35c473e83f1100631346fa8e870ff6205c05e8ec31d96054c00583dd0d86032c0a7802d1ea22d043d8884d04e22a046c98ac90bb62c646438eff01e202c40ac8e731c21016608b802d0bb62c645a2834300b203745a38ac71b5624a430584470172018208bc059017228145a1410d8cc62b1c4878b45045629ec68e8dfb0072)))) (q (q (q (ReplayFast.packedGroup 6 0x33945d682b91006002c6b7867d10121c7439680b91b4e00a45d780ab001a00ac76185b5017a37a46a180b1029e0a2c77f87b115022b245a28433077617447b88e871ea2356c14488171d96054c260840900a213e464d84ad0a7221bc1928091033205643ea8a6104bd01460098b3b168202f459f80b919a233945d68da700521cb46f48d43016200340158ec31d0e0a2440b8ecb02a60fc415c8803001635bc33e88090e3a2ebc05585b5029e0a2c77f84c108123b5c76f8d5b033a1ec45408f711ea23cfc6be887301921a5c05f8aa70aba2cec4da81050ec6014407240c9802633446728b3b175a369c014872d1bd2350c0588b451d0e0a2440b8ecb02a60fc415c8803001635bc33e88090e3a2ebc05585b5029e3bfc26084091ea235f44398d5b159200342e887b1167e16ec267809106920d3c3ea838b01f6376408580c881972cf44268be904e20c9464d811310f503263138b88817f27443d88af315922aec5898f3f00262cec05e8de905163bfc540800d0ba226d47b88e87175a33947a8810500a23da44dc8f651eaa3d140ac80910452042c6c98e731c2102f656484630a0a12aa015c7b115022cec2e88679136a2bcc487840b00e60674106802b13ad02e65a08b3f168e2b2c006890f00262cec2e889b50f62102c658807315020674306855f00572c2c08282c9005500a615c8d6f0cfa20240148b3e81633a1c66883f119ca2cec5d682b9100635bc33e88090e3a37a46fa87fb0e320d747618817134e0a22055c3dd0d85026e6fa87610d8501465a08b3b144e2e2402881fb04e221744298572810b1f3c30a80448053395c5b483c8802700340098485010a1bc2009c00d00260eec0428b4301562d1459f822d05a608a40748bd70136003400980ab01d2349c0428b430452274458c80b101562cfc074808516860b4c00680131a4e2c645a08b151592022c4e8888d123e08a45eb8b4508660eec65280ff045a00a40ce8e5516fe2f440f28b6d113a263405a829713221564588850d100a20844fa82fc81632cf465d8e7081370d7c04d86e5069212340d78455089a1bac63a8107106a17fa042c0ab002600345a280d70156003400980b1168a00841dd843306be0d441a48b41012a02e457d8b3f14d227444268ca501d21ec45a282cb04a21e8c0f6890706022d44175806b154e02143428cbd14810216534840b010902e64e88cd107e2356c13188030016004c0068b45167a0be405883bb015603a4372844d08aa10cc76b809516821ec4579835f06a200847b88eff1d0e3d4459f8d6f03ba00a4165819d1556177438e8907162a369c5408271053e2c6c14e81e516da395c6c984ff1d8639cc49285871066063418f86c31abe339c41486170b6a0ed4340813302861f0c4e18e7b09823a3c7148ecb1dbe039479f8a6b1cee326a058cb41051502b60148b3e8157174400640a1957a2b8455d409b97720d7a04ac23104662ee404c408b9332299c384408595e60b8c2458739132d017624282a6802700342e88012806300c42358daa80272d045a38acb00ba198c5f4800d168e243c5a08acb0cc602542bd805d010a03a41188b4504662ee46f784491122332c3d880131b5615e42ba8b3d167e17ec5bf885507c608f466088a9050a28dc04588f4812f06ac524409596822d1c02e8085167e09440ce8072810b2d043d88af31596243c33188451636143c3df8c270f2631dc5f181550ef620fc23387eb128d017602e8b4081072ee46f7405d801a17445a1800d00ba08a46b28b4700e72cf4331840b00d6338a02ec05d1681018622c8bed17a501765a1800d045200345a18b3f05a62f5c5a38cc7015e141c5a3840b15b2211448787b919622dcc17181551a260532006c00d16810166237899113190036356800d168100ee3d8881106d100b603580258816393a00ccaf300d6148c062400d805a176c59f8c0f004a0b2c074803b167a2134564874300d629a4006822b0f622a943de87bb195a2ccc67b8b430c0606bc0d981cb0002102c3b982e1168e02b41de824b075d00365a2800d005a2cfc01d806b04e63dc46ac8cd11ade177401283f104c6200c0058b3d109a01646f48f511ce615c400c8b3d14d201ac3a18ac9163203a442685db168a2bcc6438c89125224944938b470dca0b444ed8b3708660c3c32489b7046e0ac43f8889b12ee256200cc9751bea1b0c00c840b010500666df8e730e862c6477f8e870bb637a45a38ec30b6a369c43684a91cf61c6476b8cf90bca3b2c0a98edf098202c4204809502b23bac77683fb07ea25dc0f8400d967e00ec59e874315920094074884d005a176c5a28c0f00d629a464780bf14062d1c219800d154a2a6c4ea8cad19ee2e340d781b3114210646528a32801b00ec0168c0f017e3b0c6f48cd107e235641318053170e01646b7800d1bea1b0c2da8b3d0e862b245348a03191e17744268f511ce600645288b9280333dc458c8eff0bb637a4254886d0031014e59e8743159221343d88b8f00a500667438e7b1d1e357c79f8ec30e323b5c0a782011bee0062029cac9181e321c492892710f500ee66883f1167e35bc20988031556067401282cb005200b42ed8de91ea22d146078b1901d209445bf8da7052a2c546568761150a37d4361803b0e563224398814d1a3a2d0c3358aff1c72060c04d822715c6) (ReplayFast.packedGroup 6 0x215411e814d0c1a05a46894051951205047b2815e80832cfc2ab8b4715b22d0c11481830b360b0c12685d101fe028408380b5078e03b40db819d00ae37bc07a81fe805300340018b4304522cfc1618cc70306166c1268cd100262cec5d68ce505720fc46f48b8710062f3c6fa80330ba203fc77f8dbf1ade03540208f51168a12b44e883bb1e7e01445478b411b4e0274064806901de118c5898b0d153a2a9c55489df113a1b9c0de8af70142161474389b50ff601cc01489b5168229a4426874317de192426a89d90c8e189c4414029967a356c144819d1556369473a8e210a8e15545a983b105e60b5c1cd810f1ce631a444280f102a613046be8873005207d47614029967e2aac6b7888502b22a2401481450fc2046c2d383d30c5e04bc5138f6480e702bc1a8860305da3184117895680a300341dd85d100062d0c2cd822913a212b459f81830586093407f801316762d045648463013a01a4077889d15ee01440398143121e0f6c0ce80271ce90146028800d00062d0c59f82c30b36060c5a28033168208a42e889d1095a09341dd8ac9013a01a4077889d15ee16140de843301fe004c59d83511186180c04282ed167a31840ce8da51cea0c0c2aa813b16d501466f48cd10026339459d8bad167e000c6df8d6f01aa01045a2800d168600cc6d380c913be0fc415c8803179e37d4161859b03062d0411485d113a212b412683bb1592027403480ef113a028474387fb15ee16140de8b870dce3cfc21980ff1dfe3d44761871900a22cf46ad8289033a2aac6d28e751c42151c2aa811716a60ec46348e7305ae384470f87db02b2054c2038e37151221cc01481450fc2046c2d383d31baa04bc413864c81432d0c59f82c30452155c11c8e9117b201ba045cad50115027658a890719fe2cf43a58a690e86135430f826e806700342e8801316762d04001800d168a027456480131676118c58c800316862cfc006823901422d140098b3b0d2a10cc0018b43001a0eec2568343017a2d0c59f82c30472155c0c1859b033a00cc06b40bd967a000c5a18b3f05862c740068229198e060c2cd824d01fe08e42ab89d11592004c59d8b4514d207cc4268bef1cfe0a4c4f780e50dfa2f642b5803d07c102865a3866318760b0c176873b0f76318458a87dc813b32fc5a384331632247c59d89ad0d2a23144c68991133227444468cbf1592118c59f8b4304520b0c66380af013a1ee45b680090142143459681ea813b2d0c59f82c30452331c05781830b36093407f8b3b135a1a5448c88c500a22cf40ce8907006a01a420e80ef10aa03cc44e806301ba220c1e888ed03c61af444d8d131c76030a028cb43167e0b0c53480851ce215645a8800119fe03bc072400990c60022020c2b9082900ae08d8f65025e0eb2014c13d028a046c1e9812f1eca05ec31f4003967e003400185cd0a9a2d141a6848500262cec0cb8b3d164e09cc01583bb0866221c020800d000617342a68b45069a12140098b3b032e2cf401583bb0866221c59382730d2a0414014404180861a5c082802993a22d145a087b11592232c426874309aa2762001c00d00562d142e8805106860f04001848d18c2133c1458b4080072d140068051167e2bcc0098b3b0cf21744015855707820d0c0ad8ec3077610cc4e88b411b4e1cb43d88ac9051602f45408eff1ca2254c2168111136e03bc6308bd9071605fc2b6866b005221340f98be903ee0ac419283e11936159426a84e3153e0b9c454809d00062c1c4ac402999a20fc40098b3b175a339415c8803150a002c0148baf07ba37a46a186e7001a2d141e080ef0716318434b89b70ba22cfc76b81550aae35bc3978f51167a356c14482f91556062c0ae8da5026613fc79f8041076a37f44e18c69098221bc6be814102360f4c0978f651512319476f8e1f029e0e4c6de415b968a00ac006805107820d0c5a085d102b61234630828b099d056e4e88b450056003402883c10686004c59d8b410ba2243c1dd84330cf22bcc145820d173e39444a98b13169a26dc0778c61099632141c5807f126224d44b48965167a211c5e68b3f02b6248c2b6416b968e259c0f785c88057004c5a3800d167e00ac5a041698d2e00343988dfb0f4a19ac30c88b1127101fe426803b00fd057e08d812f07a5045e76b811682ab0b342cb845111ed050e205808480832cfc59d8a61028605ac352804105921c5c381404187f617042078040829f1f0c22d8e7d06d5016616e82df00b1019e2a982c700cd051e1f88413167d05167b5828682833da4143413d9e8e3d5209ccf450fc904ce73e8b28825f3dc4711411d9ee2175a08dcf710819045e42b85e4822716d42f2410f95a22182086c85710c103ee713871c81f31d245a740f18e923b32072c8af167d037e2f4814081b31bb406c40dd94ee0a5a06bc56f167d022e587808a80bb173c02e40cb84e22d02064c139167d02fe2e880d6817308645a140b18776305a044c089168902ae2e181e8812308940d240118022120200ac015075d014659f8b4101722d14219800d0776004c59d84630f622744564802b019600340098b3f168202e40158ac913a22d1421983bb1676118c33c89b515e61ec408980510f9e2134534874317d2021416882e3064a2a9c1f58c9b02e6132c58589d880a33b5c0098b3b16822cfc0ce8cd107e2)) (q (ReplayFast.packedGroup 6 0xfd44be89771a820d4c075402b81263cfc2fe8065005500de7438cd11ade051c6f48d5b0bba1be45668dbf16862cec6728289175a00dc078401b9c3e020c74e801b110100ee1a18c80806b044c6fe871b1dd63bb41fd81210df100ce79f85fd0c6a18b4034402b828204e4015403192123ad2013c34f192d003607080488017002c0018e8d167e2cf45a3800b132a198c565891511221e04224800d000617442a0400d8006171c5a182c313ba13d4565819d132a198c5a28d250d5e00d43698855196e1b5c0e1821505ce035c201400b968a00c41a1800b167e2d1c00189dd1596243c5778d7f004e3224490800d167636ac2bd80f6804f2d1c4878acb000627745778d7f168a00c41a1800b109a2cfc3318b4300762d0c0018aef168e243c56589dd0062002c4268b3f0cc6118c03a803300a220b402b8ac30f7605ac01388a51c9e0b4431d861d057a1e94591899b024a183439e85ad0f16299412086dc804f2d1c005800313ba014441687bb00622d0c59f80750066243c5658aef1afe177c4b5802680772cec02a80e908a636ac70481231bce25a4042882d00ae2b0c11589d503da0004727861d057a1b440c9809c801b00ec0018aef121e21343318623041a003444f86970c76187c45280410a41027626e85f4810b08a40a54051968e014459f402788c62d1c0018a690e8601ac0968ba3004e22f2028c00315de229c5d980af005100ce2318b3f0586243c565800315de35fc5a28343033a3324019882d0456245c48381d10d2e2dc40be80cf00020c147278085020100ce0ce8b45090601442dd80cf088e1a5c000803280eb118c5a18b47121e2b2c00189dd15de37b453482d117de02745a38663109a082c3a1890f1596000c5778d7f168a0d0c03a80cd004d0276039806b12d60b8c2ef8a11098d01ce56c800313922134059859d0d1e009a018c00b168e2cfc00189dd15de00c403980c6806300c4016407f8006277441687bb0f7a180c4878aef114e29dc331882b1cba393c0b18bb30bbe0364370892f0db100c64878acb000627745778d7f114e2d140188b3b01d20274490803b00fe1b942bd814a813b2d14074890f1596000c4ee8aef1afe2d0c114814b0dca26dc25880af005101fe53b809c8063000c577890f114e29dc231882b136a0aec03f8921007631c430180df006101fe00188a715de2ecc05780288063316c173400b968a2cfc59e80c901b60d0c3978d5b1bd206745a38eff00062774565890f15de35fc0188c89105a01fc5a1822b122e2cec67282891a4a2154076800b0a72155c425864f05560c140e683fe80172d1c3958ec11ade33442ee814707e2200c59f8aab01f6002c6fa83dd19121be43738133076a038c6d38bad0006277441687bd0f7636fc4878aef15862b2c02b86631e7e32c46348e73152e387c6d784c100c231943ed8e4714ee229c4da80bd0c0638f431488f880632d1c4878acb000627745778d7f01922cf459f8b4500622cec5a3800313062d1c0018aef167e2cf45a18e4b01ba2cea018c343033a30ac118803081bb000c01480af114e2eca06bcced0a722e9a064cb3f167a0324039cb471912174400188a714ee06743318b451596243c3d880730006243c4538c2080e72cec16580e912b630ac0398b15176208c42bd8dad047a0a145dc8ccb1471032659f8b3d018f000c0ce8b470cc62774565890f15de35fc061882d04561ef448b825110aa2cec41580bc8187243c565800313ba2bbc6bf8b430cc6392c29d8b3b10aa118c41580bd881633dc10740619e7e17f403040b595962134001895509aa37b430680b50d22341205ac66319c502865a28cd101061c8c70f409d936e04fc6888602810b111c15e40839d0e031a03fcacb13ba243c6e28b431aca08ac416407381d217445a2895b120e15ec118808280d304740a0851080c318d4316811d02821b5202bc9dd16262ba455c40518a7208a401a819d0906077c45a80d119a5010621e87fe801b083403f40099596000c4ee846316320db43dd8c3a800700240068003090a1bc2019c2bd05c500a65a182290586331a013c84d15bd004e1a18b43120e03b46308c5503022f7c0ae8bd51cca07640eb8ba480132cfc0138b4100122d1c56c8663108a00340018b4304520b0c66380af0306166c126801316761a4c3dc8b1b121e36043ee8cb10e761d0430681e70f4a344c0ca8619071e01844a78de2801300cc00685d1004e008c1dd8b450866133c1a880131676107c0018b430b3608a44e88b41167e0b0c66380af03061ee458d8afb0012223459e819d0bfe00a458d8b3b0d2615644148a670ef61de441885230e2a1c0a014c64f00de073c0e68a5c804f2cfc0148b4100ae000c668801316762eb467282b907e237a45c38803179e37d40148b411ce628ec5a38ad90cc61cac7608033001a174459f8b43045203fc1618eff030635bc2cd8dbf1ea22d14231890f004e2d1c006890f13a22b640018b4304522cfc0c1859b058609342e88b4504720d0c0208473091a318404e40279d0e050c6af8b3d1ab60a240ce8aab120e059454b87d11b4e00dc03480ef0e3604346d787db113a13046328107081238dc0138873062222b40b78f3f16c6014202bcb4715b2198c0018b43001a08a40c1859b058609342e880131676118c5538aa91962087459e8907006a) (ReplayFast.packedGroup 6 0x128200ac8d70ed2013429a82b5055d003e0058b4500220d0c00b830f000600a44ee8433167a2dac00785db170a2fac1c28baa801f2d14008801700162d0c0078b3c8023000c01489dd0022176c5f58925124e0114014800313ba00442ed8beb00160efc5c2801716862cfc1618b45167a067400d801d06a22b8c1a48bd5167602240ce800314ee2d0c1618b450122212c02d8015007a136408f8d730c9e073403e401d8052000c4ee80110bb62fac0058b43167e2cf4161801700362cec5a2819d077e10cc4498d510bb6007411587f4803b2d0c5ea81cd0b8a193c08a82448037000c4ee85db17d62494415804a8023000c0148aef13ba002c5a28b3f003a2cec074801100360efc1de8bd9195a2acc564401b968a2d0c00e800b1676006c0018a7700e900760148b3f08c6000c005801d077e0ee41de802500062774577822b15662b22012cb4303062f64161802d026900760148b3f0036005c0058b43003a0092016c2ed003f26d44158a77003d009659f89b5000620ac53b8b4516860b0c0c1802506a22b8c715864500c606dc3b8833d0a4609140578588804b2cfc03f884d136a29a43a1800314ee229c231805500ae2d140058433004e20ac1878aef13ba2d0c1618111004a1d0c5348ac9109a08ac51187050a460c9425b854902ea3202012c02d036e2f6452d86070f921eec3a684df056217bc012402d800626d4231882b00fe229c53b8b430586060c01687bb003d00b6564800315de27741618b450562288c492852305a20bb425b87331cce17bc3e4850b09be18f2012c63d0a15007e30185991cba02bc0318245067900765a28433058606740448069167600744da8034803b224c00e81df07723ada00ecb45011201a459d89b508c6000c4158539033a229c53b830f13ba10cc1618b6b112610840ef86970532245c53d800105a20b8c2638733030a030403188ef1d7200c200dce731d0e37a46688d5b04c636fc5a18b3f167a369c4a68b450016005c044806904ee277c566838d1abe2cec014800310562eb467283f1100625d404d8539033a2aac57789dd1dfe0b0c2fe80251d8600dc442871b022e054c0ac84c110d2115c08e809107a63b5c73380d1083216a43ea87c9005e050426d80931ae60cca00bc00315de27745648033002e176c6bf892700a9005e0198003159229a45d389dd09aa2fbc0058b450866005c3058b3b016a00fc0058033168a10cc00b8b43167e0b0c1a181f301b62dac5a2834308660e141c38389085210640be8130802f000c0148ac9006629a45d389dd17de13545778b3f1686002c5a28a77005a2cfc5a1800b168a020c5a18b3f033a002c5a2803303e610cc4da8035002e03bc01c80490b79005e5a18b3f0066002c01489b5006a3a1c7398de919a20fc46d380d31ade02e46fa8d5f028e026c6df894d0006277400b8acb1bda243c534800308c61f3c16882e319ee02a451140179d8601945868b13033a2b245348ba709aa07f45a281f31e7e10cc77f806919ca09d406a801d003e2b3408b801b18d2054c2608061002e134426d8ed7038a3b7c7338a7b18ca0574530408396762dfc034402d805a00fc59d80e9002201d41df83bd156608ac0f6407581d210cc0138639157e191201fc003114e29dc3a18a6900162d140f9884d15de10cc23189b500aa015c173866f08f2140c2858aa512fa0ac201ac19d0586000c5a28ae31c5603445ea806303a212ea019c0291592000c4ee800b168a3bfc7398b43167e0b0c59e8d5b1556067403a85db170a02c4019803f11cd00ce2ed87f51592000c57789dd1afe249467b86091d861eec4938de919a20fc41318b8712ea37d451d8da71e7e36fc0058b451d0e20ac53b88a70c0602346738561111a063c76b8a671ade23b42ee82691366268c4a480350e362b343178eed18d202845db89c3006501d65a28b3d167e2d0c739802900ea002c04183b9033a2b2400189dd15de0efc559891701b610640be8a7b0866182c59d82c3114e26d423c80af16e230bc0e384d3115500ce0ac84c10065020e59f8b3d00162d140ce8b43058600fc6414075967e2cf40ce8ac900062bbc4ee8b430586002c53b88a700ea0efc1dc83bd156608ac3dd87bd1aca04d43018b3b02fa39743c389b500c616640bb833c80eb37a466883f11ab6098c4ba8df51d0e357c5c38a3b16862cfc59e8da715563cfc0018aef13ba002c5a284331dfe36fc0138069167633941858bad10561be40128acd006e0a244428ec301f2056408b815318d21304030406981d2004471c406593ba2fac3fa8925045633dc6b2882b1675015e31381db0396293447c40418c3e1d92015cbfd12b225f464f40298056000c2e88b3f00160eec5a28433194a2a9c01480af0b1100ae5a2800b005602fc59d80410006118c02ac9c9026e0112028c53b03be01260f0837080832d140058b43167e0b0c1dd85d100562cf40ce803f1905004e2e88b430452166c1e0889d002500fe1cc84a080572d14005800314ee00ac4ee8be506a2230c04c8b3b08c600fa015c00b168639cc25680031e7e3b5c7438de919a2356c1318dbf16862cfc59e8da7129a08a42e88d6504ee277c566838d1abe2cec5d683f1100625d404d8ce51556002c5a28eff01863b0c38c81171ade00dc4428c6902a605643ea84c1005603fc3f08eeb1dda))) (q (q (ReplayFast.packedGroup 6 0x2d0c0828017109a1d0c5348012801700345a2800100422cec0058b41002e000c56489c90021005e0008b45167a119459f400b801a2d14000804301de03b40a4800304520eec0de81ab00460adc5a0802116760d3441584331aa2025c0a882f90a5e118c0ab82e3167e0bb409a800b06060fda006cb41001a005c5a38019000203a401281b5167d009600189dd195a20b200cc5d50001005e5a380171686269c5a28b3f167a11940004017968e2d0400085cf167e00340da89a11562000a006cb4116762cfc00c8001004a15445a28345168e243c565800315de06d43318c891446377455889dd0baa2d0c1158917147e293c4de81a310aa03bc0768d31016a35d45d38601167a393c297800d002d00960018b4719122ac4063807f167900665a3890f168a00041a68b3f04e6000c45380010b9e2cfc59d8b41168e198c56c89c9003200042e78b3f168a14bc4094019967a269c42686830e8629a4039895500322d0c1158633140619bc38782bb133a266c0d1881f142a0b6c2214017968e183466280168033028c234401788ce029a00ac001168a036c2ea852a80232d0442680010006055c007cb410e861f3c67b8ce303ee023a005cb4500020d34293847a80032d04000800b0bce000a005c00100161ab2006c619126d002e0008003168a008c2e8800b08660eec267802712a61b941a88349071626dc53b88a711da2614031800d13ba05845648b1b16de20ea006cb3f0ba2000c5a182c3030630b459e85150029002e000800315622d1a003ca331d590006003828b0001001e0008007000600444ee8b3d12420062003c00100221ec400385db0fe9001e5a2800b0002004400189dd15fa10cc0038ca5077e0312003c00300162d14219800d0c16229c53b80010022001c0748b3f059606745bf89071b0e0a5400b843306a2230c464863903f20efc176800e802f23b40318b3f01d20b2c5a28b7f033a000c219860b015614e418789dd19122bf4062801d077e02b42e2842500da013a007c33105c5001e3d8800313ba03a457e8b45086619ec0628ac90bb62c4c58683bf124a182c5c084250766003c4db898514ee229c1418e2b0382018c47d8b3f0596067458a80cb0b8a22f417386670426284c17b827f11fa02bc3fc8b5502521ca40034011801a03a4000800b168a10cc04a83bb0ba2026405f842506a200442e880e9120e0b2c59f4011967a005c426800314ee26dc45381c1130a2bf43d88b13154e2c34547813f11f61cf4325400d8002003400885db0f621fd2008cb3b136a000459d8463000619e457e8cb300222cf43e78c708023000c0008b3b0cf2002c00883bf0b1100460058001004a2d1421989530022320a012c001001a2cec00ec9b50006229c53b882b0f62277457e867b018a2c4c586852310fa1d445268a1306f2070450a8a17117a2034081897103f5003e5868b131592118c3d8800313ba20ac53b8ca505060b8c43e873b0ea228f45268a0304ae39741bc8a15055a20340b681fa801b002c5a2800f077610cc2e88b3b000232940068b4508660eec00188a70ba2329400e867915fa12b4084898312b20b9c4bb8c9e803b19e40018afd00562d1200dc74314d2213400189c9167619e457e846317de323c0098cb31436183463882d1065a064430d400f801e000400585d107762d142198ca5001a213453487430027000c3d88ac9171e04aa007c00b168a10cc2e883bb001e254c6418b3d0002004634b89b7168a0d0c59d86790866000c1cc8385072e2cfc5b5830318c20bb40bf8599085604c2007c00b000217441dd8b45086632940068b3f000629dc59d882b167a272433c8afd0f622b242cc887d046a284c50c827d033a174400182290b76042c34b81051179003659d8003168a189c04f81048003000c00785410ba20002004cb45086600ea000c0110006003c2a0800b168a02fc005800f1676002459f80130006247c4d68463001a2bbc2a08b19168a10cc00189dd168608a416183bb118a327c03b8be514fa29a4605819b05a2000425a85e1116a02bc1fa817d1a7e093a006c00b00262d140f9800f123e000c58c89dd109a00442a08b43167e0b0c53487430116307c5648bef174e323c3dd87bd142e28543db8ca9119a0004738819b14fa29d467f8bd1001a016459d89ad08660d0c45a805102fa08140e485f100823ad2009cb3f0006003c2a08b3d16860b0c1148907001e000c008854116862cfc161800b168a036c07680128023000c0078e8d0021005e0018a7713ba2f92008c003001e15042e88b3d002100565a182c3033a1d7c5a282f90452000c0c180ff09c217140988631112a131419f40118006003c2a08b43167e06742dd853b18ae018c46282c300162d1458c891f183e02046998433083a33dc67680010f2a0dc445a81cd0975003e0058003168a10cc01489dd002e0c3c0088343001e00542ed8b8517d624944938bab05a2000c5a28a77070a011c3b44015968a00441a1800b02222cfc00d83b917b22d0c00b800f040e00a400189dd077e2fac219860b1676118c18782c30aae060c033811905022c745bd8ea305da01ec5ea80bb002a0e841d1840f05de39942ca8ca31af20dc4026822300d61d2c11082e3149a1e9c3cf8658802b00545a2401b80162d140088b43167e005c1618343190604441838bd90732) (ReplayFast.packedGroup 4 0x2cec5a18b3f058600040068b4500220d140888013000629dc4da88a70016272c5a08ac900222bbc0008b4518b215fc59e806b0a62232c4268743174e003c0b38925181a015c281401380022d1412c8489014900465a0800b159200340008003168a15041a684330022321c00e8929162d00460058b410d5a000c4e58ac915de00340008b4516862cfc0098209160608ac008401396862cfc1618001036a2d14005834d16821ab400189cb15922c9c0c18b790a5e14c459e884d0e86005c093822b0f761ef46ff801f167500460cf8ab280172d14000800b167e06d41a68b4500e20002005c001090a2d140068011017e002c009801116762d04623800100062d140dd8b3f18b22cf40358c70802f2cf430f89448027000c5a18229168a00040088b4100ba152c4e48b3d14d22fbc50e8b3f036a0b0c277831b00dd0046005801116860a2c5a04011800600040058c5700c633aa005c00d168200045a2802100860d3421983bb0d2e35444db801700262d14006800100160eec1a6842d086631fc00b8043004603bc07681491aa22d0411481bd0021004e00d8b4280232b240018d55062208a40008149168a0d3459f81b50aa215fc1618b970a5a02dc05d839116e205f464a400b968200345a2843300020d341dd8d51136e010c34b80210016)) (q (ReplayFast.packedGroup 3 0x17540008011167e15440da8007168a0d14001800b15de00345a0854101ce044459d867908c6002400a8d31167a0ba40778c71034203f2004c001001a004400580031682001c5a28345167e2774577867b018a014c0cf852f1b19001e0058b41000615040068011001e002c5a0800101ce2cec2318b45068a044418785291686000c57789dd167e06d403c80150aa20b0c23e847f05aa2cf463082e900be213400480fd033e26dc69c8a4f14a228fc5868b131636390c38586130dd61cdc11582e31566021c45281630bc21f640038521058217ca007c0010022000c005800d1682003c2a080e6801f2d0400580030a82) (ReplayFast.packedGroup 0 0xb410002001459f40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8082000809000000040002000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8082000809000000040002000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8082000809000000040002000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 157, 174, 204, 207, 215, 229, 235, 243] 0x8082000809000000040002000000000000080084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

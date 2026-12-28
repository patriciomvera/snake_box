import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xee19c2b847)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x133836)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd95ab248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e284)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x125e44274)) (leaf 0x3bc3f8700df1b43584f05e))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x12c828)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x16224447889) (leaf 0x168eca29a)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da394668c5)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x116e2626c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x128820)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1488e0)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc9d8c240)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1346614c0)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1005f925e)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x154878)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩,(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 22 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c5788f)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11161b268)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdfdb824c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1458da)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc2d7e23c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12ce52278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xfadee25c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x172ede2a0)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11e635270)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xeadce252)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14b866)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd1d9c244)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f280)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x18ff1862e)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023c440871)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10e615266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdcdb224a)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x144858)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x11d88a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128e4a276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12d8aa)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x16ced229c)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x11a62d26e)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe75c738c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15b6af292)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xcdd94242)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x19e13c25847) (leaf 0x102dfe3fa)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x15687c)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc578a7)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11462126a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xe25bd24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x15069928c)) (leaf 0x1de3ac6786f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x130e5a27a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12f8ae)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x152874)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xb5d64234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12263d272)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xeedd63aa)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x14c8e8)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd5da4246)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13ee76282)) (leaf 0x1de3ac7186b))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10960b264)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 1 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c2884f)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x10d613266)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x145683286)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbcd722e2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e4648a)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xf4de2258)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14e86c)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c668cb)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe65c5388)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x149862)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xcbd9031e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x101dfc260)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x15587a)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 33 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee35c5b897)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x109159) (leaf 0x1358ba)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14d693524)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc4581300)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13d8ca)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xfbdf03de)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x176ee62a2)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11a804)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x139842)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xecdd2254)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x161ebc576)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x123896)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x141852)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x107607262)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x17a2844e895) (leaf 0x2b9)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 78 [80, 74, 94] (by decide)),(start h 4 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10fe18268)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12689c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x14968b288)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc0d7a2f2)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13c848)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xf8dea25a)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x16fed829e)) (leaf 0x1fe3ec798eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc738e3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11c63126e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1298a2)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x15e6b5294)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x122814)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1408d0)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x15787e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 6 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe35bf37c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15369f28e)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc7d8830e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xff5f725e)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x153876)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb7d68236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13a8c4)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf0dda256)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x165ec4298)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x124898)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x141e7c284)) (leaf 0x1f63ac658ab))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x10a60d264)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xf61cc1d833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xbe16c2784b)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10ce12266)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1438d6)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xbbd702de)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x126645488)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xf3de0258)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1696cb29a)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be35c678c7)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe5dc4250)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1576a7290)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xcad8e240)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e624c2)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0x130830)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1816fb2a8)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 33 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3545a895)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x111e1c268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x14ce9228a)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc357f2fc)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12de54278)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xfb5ef3dc)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x173ee02a0)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11f637270)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12a824)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1616bb296)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xd2d9e33a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x13be70280)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x13a26c4681d) (leaf 0x2b5)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 78 [77, 70, 14] (by decide)),(start h 2 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023f44087d)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x134838)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdd5b324a)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x148e8a288)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbfd782ee)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x129e4c276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xf7de825a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14f8ee)) (leaf 0x1fa3ec798eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe7dc838e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x14a8e4)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xced96242)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1386694d0)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1035ff3fc)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x1887092ac)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1622bc568ab)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x114e2226a)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x14785e)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc758723e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfedf625e)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x17a6ed2a4)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xb6d66234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12363f272)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12b8a6)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1656c3298)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd65a5348)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x142854)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x109e0c264)) (leaf 0x1de33c6388f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x20238440861)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10de14266)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xdc5b124a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x146685286)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbdd742e6)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x16bed029c)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac678cb)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13783e)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15a6ad292)) (leaf 0x1ee3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x121892)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x1025fd3f8)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x184f022aa)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 5 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2d4568a5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x113e2026a)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12781e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1468dc)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11f80e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xfcdf225c)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb4d62234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12163b272)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeddd4254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1626bd578)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd4da2246)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13de74282)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1328b4)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x13a2544681d) (leaf 0x2bd)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 78 [74, 70, 14] (by decide)),(start h 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x110619430)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdf5b724c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x149e8c288)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11e80c)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12be50278)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12e82c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x150870)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb0d5a2b2)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1388c0)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xe9dcc252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xd0d9a244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13683c)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe45c124e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1546a128e)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x120810)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x133e604be)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xffdf825e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x17def42a6)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x125643274)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf1ddc256)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14d86a)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x14267d284)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xba16c2684b)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x10c611266)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xba56d236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x126645274)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x12c8a8)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x168eca592)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x10215d) (leaf 0x11762726c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1288a0)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x156ea6290)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xca58d240)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134e6227c)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1005f93f0)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x1548f8)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 52 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a2d44e895)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11161b434)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14c69128a)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d653278)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfb5ef25c)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1736df2a0)) (leaf 0x2023f47d8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb255d2b8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11ee36270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xeb5cf252)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14b8e6)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd259d338)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x105e04406)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x13a26c4a81d) (leaf 0x2b3)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 6 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 78 [77, 74, 14] (by decide)),(start h 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2023e440879)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdcdb2362)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1448d8)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xbf57723a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12964b276)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xf75e725a)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14f86e)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11ae2e26e)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14a864)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xce595242)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13866927e)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1035ff260)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1568fc)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee39c5b8a7)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x114621440)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x102a03) (leaf 0x150e9a28c)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13165b27a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfe5f525e)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1528f4)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xb6565234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x122e3e272)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x164ec2298)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd5da4346)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13f677282)) (leaf 0x1f63bc758ab))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x10960b414)) (leaf 0x1de33c6584f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xbe16c2b853)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10d613424)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xdbdb035e)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x145e84286)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbd5732e4)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13b846)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf55e3258)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14e8ec)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3ac668cb)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1498e2)) (leaf 0x1ee3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x121812)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x1025fd260)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x1558fa)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14227c4e89b)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x11361f26a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe0dba372)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x14685c)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xc4d82302)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12f65727a)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xfc5f13e0)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x176ee65ca)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb4561234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1398c2)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xed5d3254)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x10f18d) (leaf 0x1626bd296)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xd45a1246)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1418d2)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x132834)) (leaf 0x1de37c688cf)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x2bb)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(start h 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3345688d)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110619268)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdedb624c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14968b514)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xc157b2f4)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13c8c8)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xf95eb25a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1706d929e)) (leaf 0x1fe3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc758e3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x138840)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xe95cb252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5568)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x122894)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d280)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x131832)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x1578fe)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x115623444)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x153ea028e)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc8589310)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x133e6027c)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xff5f73ec)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x1538f6)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb8569236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x124e42274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf15db256)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x165ec4586)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd7da8248)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c4f6)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xf61ac2d84b)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x10ce12422)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xdb5af24a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbc5712e0)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x126e46274)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xf45e1258)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1696cb594)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1de39c678c7)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x117e2826c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe65c5250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x157ea8290)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xcb58f240)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1308b0)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x181efc2a8)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2dc4f897)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x102159) (leaf 0x111e1c436)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14d69328a)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13d84a)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xfbdf025c)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x151872)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb355f2bc)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11fe38270)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12a8a4)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x161ebc296)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x123816)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13be704de)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x106e06262)) (leaf 0x1de344678c7)) (.fork (.fork (leaf 0x17a2744d81d) (leaf 0x2b7)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩,⟨⟨(up h 78 [77, 94, 14] (by decide)),(start h 3 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023fc4087f)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1348b8)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12681c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x148e8a512)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc05792f0)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12a64d276)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf85e925a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x16f6d729e)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3ac738e3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x129822)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4294)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcf597242)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x140850)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x103e00260)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x188f0a2ac)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 5 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 49 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3ac568ab)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe35bf24e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1478de)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc758730c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfedf63ea)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x17aeee2a4)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11b806)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a844)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf05d9256)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1656c3584)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x124818)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b284)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x109e0c416)) (leaf 0x1de33c6384f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 51 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd219c32863)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10de14426)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xdc5b1360)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x146685508)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11d80a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128649276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12d82a)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x16c6d129c)) (leaf 0x2023e47b8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1378be)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c7250)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15aeae292)) (leaf 0x1f63cc698b3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcd593242)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x102dfe260)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x1857032aa)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 6 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3945a8a5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x113e2043e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12789e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x14fe9828c)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x11f88e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12f82e)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x1776e75cc)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb5563234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x121e3c272)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14c868)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13e675282)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x108e0a264)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x1ba2744a81d) (leaf 0x2bf)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(up h 78 [74, 110, 14] (by decide)),(start h 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be33c4f88f)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x110e1a268)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdf5b736c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x149e8c516)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12c651278)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12e8ac)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x1508f0)) (leaf 0x1f63cc7587b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb155b2b4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11de34270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea5cd252)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15eeb656a)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd159b244)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e4da)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x105603262)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x17a2744d895) (leaf 0x18c7112ae)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 78 [77, 74, 94] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba354668c5)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe45c1380)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x148860)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x120890)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13466127c)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xffdf83ee)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x17e6f52a6)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb956b236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x125643484)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xf25dd256)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1686c929a)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd8daa248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x14267d4f8)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e41a)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x14227c4b88f) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d26dac0e1051d36ce22a8cf89b63340c21c847f086936be0a887f9029936b639a87371b57044c3dc4da98a76367a6d3c7bb087213fc6d2c5550ab61f326d1c5fd108e18026d0c6a30d4a33e26cfc60b0c0a33f26cec3630c16177a6cdc26f060136661fb87b29b2b195c6ca4d979b1a19146cac65919f9364e1fd87b29b230ebc1d687b3011e363e05080a319f536363208cd50c89362e0ee81df19f536265f08bf09a83350453a4d879a8229ca6c2cd4114e1360e6a08a6e9b0335045364d299a5226326bfcd29131535f669489889af734a44c34d799a522612691cd2312fd35de691897c9aeb348c4bd4d739a4625e26b8cd2312ed349e69389629adf349c4b04d6d9a4e257a6b5cd2712b935a6693895a9acf31cc4a94d099a1224026b2cd0911fd358e68488fc9ac3342447d4d359a6a2382697cd2f11a1357e69788ce9a6334c44614d259a622302690c8b31a4234944524d5d9a4222826adc7ad06d135663d780e69aaf1ebc0384d558f5e01126a9c773075a14226a8c25b0129353e31687bd049e08b26a6c7b90972208425b4d4b83de33da6a4c44d096d351e25d843f094d351604b87b49a872a2c2d78a8c9a8329a46828a6a9a7f259422289669a7b14b429785310a6633f431186250f9934ee08887b89a371ebc68f80e49a3b1ed404a8c0b013134ae35386a919f1349e4ab8d0312b1348e4b989751a3f11643dc80e308b61f02696c98f132234ce07d87b708f61ee2694c9811a16260a69cc9431282245c3f5891898e724146398d371a1224f469c88f1120224446398d091a6a24f469c893f124a249c48b8919121a23fc69488ee9a7324bc49688e70fd223a2639cc731a7234244818d3711ea34cc4728d2f11ae34b468f8d231a4e34ac68e8d1b17de2fb44334d1b9a3621d268ecd1d110534ae695888c9a4f349c44d4d239a4622aa68fcd1f117534b669688c89a73241448a4c739a1234dc69a89291256245c48c8905122224044798d2991c223643f188da9a4334844478cff1121348669088929a1323dc68488f89a6f34d469988e29a6b34d469b8d291a4a348445a88b7115e228c452889f112631cc4484d379a62231269acd2f11a534ce6998d311a5a231a699cd2f11a934c645e8d07117d34be4658d01119934b668f8d291171347e6918d1f1151348e6938d231131349e6958d27111534ae6958d2d17da2fac4324d2d9a3621ca695cd1d110134a668f8d25114d347e6918d1f112d348e6938d231111349e6938d2917d62fa44314d299a3621c2693cd1d10fd349668f8d211129347e6918d1f110d348e6918d2517d22f9c4304d259a3621ba691cd1d10f9348668f88851a42348c5f28be310b9348e68d886a9a43347443c4d1f9a3e34845f38be510bd348668d886c9a3f21ec68ec7af10ed346e3d588689a33002440b800a9a2f002440a800a9a2b0024409800a9a270024408800a9a230024406800a9a1f00243fe800a9a1b00143ee80069a1700143ed80069a1300143ec80069a0f00143eb80069a0b00043ea80029a0700043e980029a0300043e8800299ff00043e7800299fb1ec43d687c899f71ebc3d587c699f31eb43d887c499ef1eac3d787c299eb1e9c0054cf38f46002a678c793001533be3c8800a99db1e3c0054ceb8f1a002a674c7410015339e39f800a99cb1cf40054ce38d16002a670c6890015337e343800a99bb1a140054cdb8b82001a66cc5bf000d335e2de800699ab16ec0034cd38b72001a668c5b7000d333e2da8006999b16cc0034ccb8b62001a664c58b0005331e2c48002998b161c0014cc38b06002a660c581001532fe2bf800a997b11bc0034cbb88da001a65cc46b000d32de2348006996b119c0034cb388ca001a658c463000d32be2308006995b117c0034cab88ba001a654c4330005329e2188002994b10bc0014ca3879e001a650c3cd000d327e1e58006993b0f240034c9b878e001a64cc3c5000d325e1e18006992b0f040034c93877e001a648c3bd000d323e1cc8002991b0e5c0014c8b872a000a644c3930005321e1c88002990b0e340034c838716001a640c389000d31fe1c3800698fb0e140034c7b8706001a63cc381000d31de1bf800698eb0d540014c7386a6000a638c00706a20012637c007069e0012636c007069a0012635c00706960012634c00706920012633c007068e0012632c003068a0002631c00306860002630c0030682000262fc003067e000262ec003067a000262dc0030676000262cc3350011315e18d800898ab0bd40044c5384d20022628c2670011313e1328008989b06b40024c4b83560012624c1a90009311e0d38004988b06940024c4383120002620c187000130fe0c28000987b060c0044c3b8302002261cc17f001130de0be8008986b03c40024c3381de0012618c0ed000930be0668000985b032c0004c2b81920002614c0c70001309e0628000984b01fc0024c2380fa0012610c07b0009307e03c8004983b01dc0024c1b80b2000260cc0570001305e02a8004982b014c0024c1380a20012608c04f0009303e0268004981b012c0024c0b80920012604c0250001301e0118000980b00840004c03803e0002600c01d00012ffe002801b000d2ff60028019000d2fee0028017000d2fe60028015000d2fde000801100052fd6000800f00052fce000800d0005) (q (ReplayFast.packedGroup 6 0x300c0168c11181e00ac71787b91cca0eec72f8dd91b9239540b387b89cab38e472c8e4d1caa347c08a82dd05c60b943e0844f08aa38b272ac7b7005600b46f687191ca937263d983bb1c0237643dc87b71bbe37bc6d58e591a3e1fbc17287c11b9204d40a48e6319321c647104e2d8f6638b4726c3a90f6538e63d98dd90f6e37742ac87ba9c8f33fc3c3852108aa378467c4e3b8e3238ea724ce1f1c32166c67e4e219c3e38847248e471c7233f2706c7b31cc610543e08e0d07463934709cdbf19f1397e6008c031822303c71787b91cca0eec0488def1b56347c3f787c100da37266e48787029213dc2904e658f721ed40b680969c5b367c67e85a90c06170c1d18cf89c771ee43db8e3b1c3e13c43c38dc90a4e386464d859b19f938ee3e082dd022a347c6f68c9b1ca938be717867f1c7638b470a87b69c771edc38c8e3a9cc339847328e5e9a2b34545e34e5b9a2a2f12726c7c10e421c743d9866f0746398c6d084171c9a396a71dc7b91c5e19fc71687b71822300c6008e3b02e238447094e3b8f7238bc33f8e2d1c76024c1dd87b7005600a43d98c11005a300c6008e3f1cb238447098bfb0b8a17746cf8e191caf059c72b4e2d8f6e1c647164e6b88e6114c6db4e678f021df43e64e2d9c5a38ec7178029005600b46838cff1ccd397e36587c09ccf1edc3d98e670f660eec0498e5e9cd31edc733cdd50f7610fc6e94e6599ae336c2ec4e638f6615441ea83f49cc3332c66685d89cbf397c3db8e1f1baa1eec6e983a1074e10e467e858f19f1397e1f083eb1c7e20742074e2d9c5a09443de4e2d9a0e3004601802d182200ac01487b31c5e38ec60281ff1c6a38b404987b70e321ee41dd85c50bba18145fd8cfd1a36059c0b88e591c32395a72ec12f17f21eea728c7b70aa2394272bcded196a373a68dc7b90f6e37bc6d58d1f0e621fbc3e0869d0e121e740a685631c721e1c3664bfb874e1eea5fcc52f0a5538b63db87191c5a300460287b900521ecc01581ff1c6a38ec717809307761edc608802d18062fe45f9816702e2355c70080751c42004c0748bfb05ba045468f8ded1936394c65a8cb91cb2127a5fdc7b900521ecc0158c11005a300c6008bfb19fe2fd43e08d1b0f0e04541728e57089e37b465e86c89cb71f043d9855107aa38341fa8c99082a105c67e87cd0b521df436d86ce9cb30f7c1f4840c9caf341c72b83a10f75395e3e087871c3e36843678cd719fa0e9c3dd4e559c86394e6cf85c50bb938b66008c050f7207fc6088c03005200b471780931c760eec0158bfb17f22fd45f98def1b560b741728e2d0f6638d43db855107aa0fd464c87190f6e154468f8e351a0e387c7248e5119f938b60a481351c5a355a727ce4f1c9a33f2728c4831c9538363cd87810ae61ea2726ce4d0f821f3470686dd0d9939363e08e470d8e1b747264e4f8f8216a472386c70db639363c087cc9c971edc2518cb3094138e671c87b69c8f391c3e04e498f8216a466b8e478d9221643654e458f6e11fc21b84a09c8732e465a849e9c83120c3ce87069c7f0f841f5840c9c3338643db4e3b8f6e38ec70a8e3b1c5e024c1dd87b700521ecc0168c03180a07fc7188e351bba158c0a6857d1c7b19fc1bc8e009c6f0f441cd4e3b9c7638dc717809307761edc01580290f6630440168c031802341c709866f1c0538ee0ff8e2f0f6e00a40168c050f6638d46ee85590f7538e665d8cb7093d38de70881ff1c5e3014014802d0f6e1ecc71a8ddd0ab21eea71ac6751c6708bc3de4e318f6637ec3de8675045d38be3f387b49c5b346c03a82f301d138ae64e8cfc9c5333f46cf85c30b1e177a713c7b905c636aa712c70510b61c0a711cb6f05462dc2710c5e90be2177270fc5db1092176268acbc11a2a2f0a701c7b30f6a37742b085571c2238543dc87190f3e17140b881671c0a176c2ee860719a6380c38485ed0bd63802701c7b319fe2fcc3538d2b1bfa0f4467683f9073610443a58e029c3b00a433787b29c3700a401687b70f6619bc6ea8ddc9bbf377c3d94e019c021ed270cccab195a127a70bce111c2638566e387bc9c271ee46f78dab0fde1cc46fa87c09c230cb43de4df58e3217146fa4e0f89f613e467c4e0d8efa1aec6f287cd0e3a132c3a14e0b8f0e115c2904df18c6237c2704c4550f81381e3cc87a89c0b182438e85dc9c07149c6578cfc9c031024415840a99db37b42908ced1bff1e0c3e64dfd89ea13cc67c4ddd9bba1eca6fdc7b30aa20f541f94df9901608ba6fbc7b90b8a1c646d58def0e621fbc3e08df58f3e1a743844c8f991e33e26f9c1290291370623c870a9bbf37646ef85511b8137c63178cf89bdf04643dc4ded8a5620f42914deb993e32d467e4de9895e20d42584de38f660fc46e98c9f196a367c6f14de7845a1ef26f2c6070c121f326f1ccfd0b3617626f0c5c30b2a1c642ed4ddf8f6605346a285631bbb0fcc41583f09bb716bc3e04dd98cea375e11887bc9bab15643dd4dd38f6e128441a849e99ab32846cf8cfd19aa17626e8c5fb109217e26e7c7b7093e177465c8d9e9b9b16843b786b09b970a5440082969b9313c43c385209b8f0cb4198871908f21cbc6e2c5c50e05370e0b681509b831ef43d98d4504620f5433a83f29b7f170c6dec5950bb536ee3dc80e105ba34ea6dcc7890a4136de68184e90872) (ReplayFast.packedGroup 6 0x17143db87190bba36b46438dbf1bc138467088ca69c6b1edc38c8ca71c6a0cb43de4bf597621dd45d94dc997720c545dd4e359802303c71a8e511b9232343db4e358f6e1c6471a8ca717ea1eda721c5cb0d4e1c025facdc70f7938d63db80290f66375471a8bf5194e00a43d9802b0f7a30446018c01005a1ee43db8cff1c32390c70b87b91ba21eda70bc32d1c2e058419881711c8e17147228ded076e33e469587090e4636fc3d9866b0ce637fc70784df0f752fd601487b30056329c3db8c11005a341c6018c0119fe37543d98bf517f61ecc33f87bd0f6e38c412787b90cd619cc72687b30ce619ac3de87b71c621ee463185c31c520ecc6548e3902e20cb41988d2b0e121cc43968723022a347c6f78dec99531ef465487c09c9b37f47268e3902e20cb419885c51bc20f441db840d082a104467e8d9f0bbe332c30187310e46045468f8cec9c9b1ef465487c097f737742e285dd17f6367a6f0ccf91a5611fc3804def8a6e14e43e64ca9865a37d63938df49c631ee46e8c1671c2d38d63da824f0f7938f6350869f19f137666cf85dc9cab272c4f04ca798023014014802d0f6e329c6078e551bb23942729c3b30a4d37663d98dd91baa37746fdc3ad0f75394604d87b4994f1edc01580290f6600b46028cff194e39446fd87191ca61c642ba867f06f21ef4125824f101638f471a83b71c3e33e4662872f1ba1394e3db84bb08e610dc2524e51994e1edc01580290f6600b46028e510aea1ef4127880b1c7a38d41d987191ca539463da824f0f7937fe3bf8dfe994f1edc38c8ca69bf71ed412787bc994f329c6088c03181e3004014802d1caa1ee40158c0519fe37ec7288e31195205c44138def029238e468f87bb09ee1f0429787870a4932a63d987b7195215643dd4ca98f661ef44058e351bba38647218ded190e39146df8cf89c63303c60080290f6600b472a802b0f72394460287b71c6215643dd4e318f661ef44058e351bba38c41d387ba9c8f105426485849c731ee46f787ef1b5539a66f285dc9c63367c2e285dc9c87390c3db4e518f6a05b404e4dfb80521ecc016802b180a37ec72887b30f6e38c42b6867f07aa1ef4127880b1cd238d46cf85c50bb937ee3da824f0f792fd612587bc9c6338c440587bc9c1f1edc70c8e430a5139a66488c99081936865ce8d13173d329e0148ca7005600b46028da10f6e1ecc38c8e690f7a202c71a8e0f1ca536863db80290f6637546008c0f1caa368401487b3005a30146ee8e3510161ef2707c3a70f75398e3fb814a9b431ed40b4809c994f00a465387b3075a1eea653c0290f661edc3dc8dd51802303c72a8ca7005a30146ee8e3510161ef26f9c1671be539065b78b710dbe1b8467e4e278f7203840b38dee994f1ed40bb809c9bbf33f4717c59b0c91395672a8029005a372471787b70056341c6028cff0e321ecc6ec8e1f0f6e0ea41d18dbf0b36377c67e8cf9097611cc2524ddf9c3e0ea41d18dbf0b3633e421b8cfc9cab1edc38c8c05005200b43db8e2f0f66376472a80290f661edc6ef85590f75377e6008c05180600a40168c0f0f6e38bc6ef8091194d39563da8ddd0ab21eea702c06f07761ed266acaf31601323623c872f0b8a38926f1cb3f1a222d02653cc01180a300c014802d181e00ac3db8e2f1bbe1ed43f28cff1a0e37240ba8ca69cb72ef472d4ca78f6637641f883f300de387c3db8ca71bc6166c6a78c8d1bda149c225877f0f06335467e86450852109c3b587cd0b8a3812653cdd31bc636fc67c8451194e14aa701c7b502da025a70ec7bd03da08b2732c5dd0c0a37ac6e74dc99b9233fc6838c01180600a40168c11181e00ac71787b91cca0eec3db87b31c3a38446e44e1d9bee1c643cf85c5012205c470e85dd1c0636b42f587091a560e843dd4dad8b8a1edc38c8e010bda1c2469583a10f75372667f8d07180230146018029005a3044607802b1c5e1ee473287b71b9205c46ef87b902e237bc6d587ef0f820eec3db87b31b5a39547138e409cab1ee46f78dab0fde1f046d68d1f1caa052427b87bb0f0e0e841d385251b4214bc73186c69b9330046028c03005200b46088c0f005638bc73287b71b92383c6e48c0500521ecc0158e2f1bb233fc6838c01180600b46088c0f0f7239941dd87b717ea19dc33e8dfb1caa38e41d183a91c8e1f0438c82dd1b7e04547298cf91bfa347c695847f086e10d271ccc01180a00a40168e2f181e38e47324e0f8e321ecc6ec83bb19fe19dc2e287bd1c0a177411685eb03e236fc7078e5519520e8c6958de119f132a667f8dfd0f662fcc6ee8e370aae15846958cf919da32a43824e418e321a747204e638b5233f2713c7b902e236ac16a82e11c4e37bc3f787c11b5a347c3d98dd90f6e15447318c99080610046e885a919fa39343d98dd91cc6100c23e8e0c9c9b1c647254de188fe1c12707c55107aa1e742418e0f0a95391e67f8e471bc237f26fdc7b31bb20eec3db85511bf6398c72683a3082a38ec3dc8cff02ce1ee43db8def1b5636ec68f82d505ca1f046d08e610e3a1c847274e618f6e36fc7308cf919fa11f47254dc98f6e00ac6e4871900521ecc6838c01180a300c0168c11181e38bc3dc8e650776397c6ec85c50bba386c72c8e4d1c92367c72b8d1a9cab1ee40b38def026a05226e4c0290f6633fc6838c01180a))) (q (ReplayFast.packedGroup 6 0x3b1e3e0830b1d8d36b611982571b59346e6808d1a9efb33fc7164f7b9a0201ac02d4d119a22197c3464e079a32381a7bcc67f1c3938de6808e369cbb04a472e4d479a8e1eda7bbc2111002084a7bac2df1a32094c18f83389ee73074612820e9ee3052c3f9814e9edf1eec28388250a093db62bd8d190e7219f43d44e6b8d4a39aa7b5c4b30f713da614787c09ecf140c3dd4f658a021eea7b1cd0f0b093d8625a87b89ebf12dc3dc4f5d89521eda7adcd050b193d6668987429eaf345c19b4f5581161eca7a9c2350f793d4611987bc9e9f0fcc3d94f4d87e21eca6accd1f1ab1355e7028d569e9734140c54f499a0e0e3a7a3cd110d193d1614287be9e87340c0674f419a2209aa79fcd0b08e13cf6680805a9e77023c3d94f39810e1eca79bc0890f653cd604687b29e6733fc0134f3185121efa797c2870f7d3cb614887c09e570a643e04f29852e1f02793c2950f813c9668982f69e47340c21a4f218d6a1efa78fc4a50f6d3c7624f87b69e37129c3db4f1989421eda78bc6b70f7d3c5668b87a49e2713fc3dd4f118d5e1efa787c0950f693c36680839a9e1710243da4f0988161ed2783cd1906713c1615282a90f953c0e2978dec97f3052c0a687f709c2112c5fc4f018f6e11e438c84a49dff340c2758451086934be1b387b69adb35b4697894b129a250c4a08d391dfe34bc4a58d391282250c4a68419125e24cc48e89051d493bfe3d980a9125a24cc48e89051d4934be6978eff1e0234bc4828ea5123e241c6b08e8f1d2a357c6928ea11aba22743ef889e9e0334bc48c891d120a3a9277fc917123a24147524efd8f760eb43b9844509fd3bee3c384f11c893be63e083130f8203847234ef7847e375a77ac7b502ee00ec04a4ef3938a130c4e34dcd9b9a1efa778cd1906420ce2777c0990f693bb667f85c706ee0d5a6a4c7b909763522775c70710961bfa750cea111612fd65fa8bb69dd32fd45da4d2f9a5e24e274ace9511b93a3e74788ea9dcf168433886409dcb1eec1d58ee09dc712c43dc4ee18f7614c42814edf8e1e1c5c6ff4edd85ce0b5c3e54edb847e16843244ed997261cac5ca4ed795ae078456c4ed5942a14d450b4ed39622196c5894ed1949e3ab45264ecf944228543fd8a169d9b2b5c3068ad89d9719843e64ec9845a1ef2763c19f05313b1607082969ccb39941bd87b49d871c4c7394ec1875619c475fcd9f1d0e33f275ec1170f713aee06e856b0f713ae63b687690f993ade119880304593ad66ff87cd0ed21d7a759c3b91b713ac62e6835d0bb53abe23f848519f13ab60ba85790f693aae096812b19ed3aa63dc84571c693a9e248849319f131ce14987c09c8f0bac7234d6799fe0d5a6b2c48d090e33e2684c5c50e22178a693c7bb0a0e20bc2814d23887a13fa620cc2f188233da694c44f0a5e1492690c7b51a8a1f9c04e4ea39d4634846948d231ade25c46938d09120a35944868d671a722482684cd671a723424492893b18e62552690cd2d13353a8e4ce89ac9a6334b44cc4d6f9ade34c4697893b1d4634244934d3192a234bc49b892d125e253c4a187ed128134be7518923120a3a966b189089d47358c6b2890e9ac7358c7518ea51a5e34c47508d209d4b3a5446f4ea39d1e23b2750cea10f6a22b41bd88ae9d4322b473288ae9d3f296c6878a5c9d3b2a646868a9a9d372a9c2e48aa89d333a643da8b3704be2cd274ccb350cfe2cda69acb890e362e2a74bcbd11a2e2f4a69bcbd91a322f6a684cd65122634247478d3711e135966b28e971d2a34d274bce8f11dd3a5646c87bb075e236a6a1ca8d1a861f040d18a8a9d271eec3b88e91888613fa747c8e71c0a23a2746c941128610b42158cfc9d172b445708ae315ae2b645658809158d3a263b884df0ec13a1e2cd85e29d0b19b433487cc9d0714c42978d9e9cef34140d98e769d0318643e64e7f8bf2180c1b78e3f19fa18443e64e7d8c0617f4668836f19f938fe3078e3e9cf71e5438b87009cf31c8c38787049cef063c0c54e758f76110c3dd87710aba1412739c707109a1c02738c3a70a1139be28287ba9cdb110c2824e3f8c2a33f2710c6930e261c1271dc3ab0cce38ea716c3d306b20d5a68dc62b07460e6a72bc3d107a633e2724c5c50e221c1272cc7b50766102c64f85269c37174c7194e5f8752340431583b11c6d393e3dd87730a0139863dd8caf195614026ddc7b9096639346428cfc9c7718fc42886469c1b1efc35988430d6933b63da8c971942102a6f7ce310a7a3792654c4fd0f7539363dc8e35195a12ca718c53f0a82367a5fdc1e903ca33ea707cb110cca2c4a722c75910a21d826a5c1eb1a95311e1058c470421391e0cf828e9ba31a5434b8cf89c2f128c3db4cb38f7232ac65984b09bc3104c67e4c878f7a0cb41184e198b9e174467c4e6586fa010c3dc4c89853e0a8467d4dad8cfe1ed2713c6b10f7d37de5b786d916e137566ca820d19c3198c3338cfc9987330c67087cc9c23198c330866719fa13143e64e35895e1ee2608c7c103320a7c600c2990fde0a4a601c4d3099e1f3270ac4d109ae1f32653cca70f6e385460180290f661edc67f8c011a0e00b4608802b194e38d47088dd50f3e1edc38c87b30f7237dc6fa85c502e21f04713816d0cde37742ee8dad0bd61c2469583d1076e32241ce83f51b3e399470c852a9b5b) (q (ReplayFast.packedGroup 6 0x1edc8349050a0e3367c67e85a70c0541be2ce85dea0db3c6463e8f1aa0d73abc3804f019e0241a64168e16a0cf05643db83630e32413c6ef8c850b2a3abc70b50658f6e0d8c38c84bf1c2d418e5c982ef172941867c88e991a2a3e4c6bb8e5b1add417e14d87caa0bb074c0eb8ec8a0b714c467e5039a0721f0281dc595207541660b787caa0af05a43da5055837a06e475550538f7a3d444028e32a0a33c7478f81591a6636ba822d045108a4132827c363209141361b8872f0bfd412e3db90498e32411e2ee883f0bbd41161b8872f0bf93c2e3da836f1e15410e29885269a13367c67e859d1a1141066558f6ea07f10fc789503d9a0a40ee1ae8cf8a0730a6c16c8f289cbb04a472e90311b2e365441286470b3633f429883b50a4d397641487451cba365a81bce27196e3c5a81ac3630bba40ce6428e16a063112c2978528a05f1edc21f852f1edd40b638885a11bbf176c63f85e29b2f365c6ca83ab1bbd40ae2d087790c8140a61b2871f0bb5409e16982c4a04b1ecc33783650f660eb42ac8f4ea04711e43db502182aa05846d7501f82aa057c0a74e5d8896397280ec7b502da3bba804c5512011406e3da81691e1d40667898c9b1cdd405e294852708960ecc6cf50158f0e3f947418d9f2027113c29450119ed2082c68f8e051bd9403e0d1865304154036391870d0e11402e2a6900988ea152a803c0ff0202352a802c0c301821f2a801c35b1acd40062c985a51eb53ffe12782369ffb1ee439284c11ed53fee2fc85fd199a36ea7fcc48108fa33e27fbc35d1acd3fd6139827119ed3fce245872f0dfd3fc667e8d9f0b52180a66bcf2119ae389a7f7ce831b3e11047b24fed8b2e3d6a7f5c54d1fd3120c2a54fe787563d9c65186449fcb0ecc298852b1066149a7f1c6d50dae33f27f0c7710eb53f7e06d8f429fbb120c38c8e72980330043e04ec389063b0a7edc76f0d261d6a786c3db1e193f660df81c119ed3f5e34c869b19f13f5626f87ba9fa72c6c5848af515f13f463e0829d06123caa7e7c7c10626037c7b44fcd95ee2c1a7e5cadb15d93a6e74d8ac89f932adc5644e9d956e2b327c5cf8b1d393a7e74f8e9c9ae3286c5164e81943628ca7c6cea114093e3e4f88a049b0727c45054d699ad227826c0c9a3137535f64d189b49d373a6c7c58d7d1b0229fa74dce9b15713e2e7c58d831f1e29127c5cf8b1f1a28ba7c5cf891f1628727c4cea11f12281a750cea11d0227ca750cd691d42278a6b4cd2d1ad22732696cd2d1ae226da696cd791a5a26927e3ce3f0d01345e2ad8d170cda1c843bb87a49f8b1e843414bf584c608a274bc333048534d619982269d4b0ccc0ae4d639ac63a9448e4f9b9f36358a747cf9b12663a3c69a89489af33e6c6bc8e97126936866d08bf49f2b36847ca4f919f223e527e1cb6d16f53f065b58b7a9f7f2dac5bc4fbd96a22d7a7ddcb5116b93ee65938d5e9f6f2c3c58f4fb5961a2c7a7d9cb0f16393ec65868b1c9f5f2bcc5814fad95a62b927d5cad515c93ea656a8ae69f4f35ac5614ed19da22b126a0ca391a813e9651d8d409f47284c5124fa1942228927cfca13144d3e764f489fc9a6334c44ec4ea393ae3a8c4e04d63926635e27cdcf9b1ac6242a7cdc907123d36265e58d889adf2f246c44d6d97962f3a6bbcbc9179d3e667cc89be9aff3e644de4d319f323a8c4e14d7b9af6269a7cccf991a6235fc6bb8d6d1ade25ba7cccd7b13553e5e6bd89a89b132f346c44d15977e34525facbaf17e93e565d68bf49dd32eac7744f9397523ba26d0cb871b413e465c28da09abb2e0c6ae4e9997023572692cb7f1a49357e5998d5e9d2b2cc474a4de3965e378c74c8b389bc7378c5a14d6b950e35aa768ca891ad535ce5428d729a872a0c6b94d75950235d274eca7d1af93a6e6c08e9b1d3a29ec6a18a8e9d3b3a7454e4e9b9d362aaa6a0ca4b1a81361e5248d869b0b291c6c24e9f9486360a6c0cf8f1b023a7c5208ed114a13a7e74f8a5e9f1f28ac7c6ca191f17280c7c4c9ef1d03277c750c9c91ad326cc6b8cd2d134135e64a38e8e9a5b34d46968d791ae225a44a28d689a5b34b44c94d3592623a5e483891a9ac3227c6b04d37913a35826c4cd891a6e3a5c5eb4d379a6e2f7a6c4cd891a6a3a5c5ea4d359a6e2f726d0cda1173634d45c84da19b422e926aecd5d173234d45c74d5d9b422e8a692cd25172e34d45c64d259b422e826afcd5f1d322cf26afcde3168d3a5674a8e9916753a566f18b449ad735ac74a8d43152d3a5674e8aa49ad73a6c5594d739ae635ac6a18a949ad73a745514d739d362ac26bacd751ae6350c5494d739d3a2a826bace9b155d35f66be8d751a862a426bace9d153d35f674d8aac9a8335046be8ed114b135f674f8a669b0f361c6be8ed114ad35f674f8a649b0b36146be8ed114a935f674f8a629b07360c6be8ed114a535f674f8a609af735ec6be8d6d12da35d26bdcd2d132d3a3e7478d7b1ae635ac4b54e8f9a5a26526b0cd611d1e3a546af8d251aba3a8271fc67f04be1ed273fc52d0a6214cc2978e7f0b5233f41b785fd1c7e3a02743c52d0a6214cc2978cfd1d0a3a1a7c3cd9f19fa178466585fe9c5b3abc70c8cf906ea38b2708c6651c213b2e5888b131c1e3b2a7c2c76f1db53e0e680839f07353e063de81f1049e3ada7bfcd170f2a1e926e2c7191b89) (ReplayFast.packedGroup 6 0x436c2979011034632b42958e0504221edc87f87bb0a5e1dfc3c1843f222639bc2ad8dff1bca19847a383ff0c0143fe87f87b49cc31ef411d823d04721e1c3e08315206e42343bf87830f76437c297816120be30040d186030f6e10fc8898e6f0ab63792655c7b90e5e112c6558e051e061eea655c315188e403c2fc8e6506f239446c787b4995b1eec29787c11a3e11246568cab1cc23ca473783a520be343c0b0814d01f61edc38c855b1e3e379481d85e29f6f3edc7e98fb920f544763de823b0ce208f411c824f049a1ed488e910d0ee61eea886c7bd049e1ed411d8671221a0ecc88b87bd049e1ed485587bd047619c43c1877f21b61eec28a851d049e1ed41db91150e461edc38c843f222639bc72788230ab60ebc6ff8de50bba178c6978f3aa21b397458287bd0ce21eec88687bb0efe1e0c3de824f125a1ed4126823b0ce22bd411e82391642447c3c387c120c61eec76a89eb062a37243bf878321ce3b348748ab514022b1c4828b4913ba2bac5148d0b21aa436c7818c11147a347c2258449195a32ac73090931362271c4b383a5075a3a8c6bf89191f3a274c6b18fa113ce3e5c6a089f913723e9c50689cf1f5a28844f28cd5146a27d46c38a091a86287c55f8a31159e36145708d7515e22aec57e8acb16162b747db8aef1f722be47e98b09164a3a545a78fbd220a0bbc7b48f2903f6067482f8b1102c22c540a68b2301f203dc6f18b7d1d562d345d39106a23f429c3db87191d7e3b04772882d1c9d44363dc872f221a42ba88ed11d0ee61eea88ece070f76433c81e85270766445a828c527195e148281ec533214d381e3968e06a19f43343dd812d025640c480990370a5e1ee43e085270a520edc2248cad219e417c0b0902101ee03ec3db8cf70e3240f482850cf8f820bec600908f03463aac67f90cea237367c6f2841b07663c2288cc7190e01445e75f87190f6d3cee31e8f3b1c2710947a351158f0e1f043de823b0ce21e0c3bf90370f760c5412787b50456093411e823921b2437c0b0905f1802423c0d186030bf239941ba8d2b222a3aac79987b71a5e1c646d88e12a22b34ac30386090eb61e546ff87b722271eec21f85551cdd44463248c9d0c81342611d86711a123e1464e8ee6a06f1efc34985a10e2240da887c19d1ed144362258f02a217367c884cee50756393c41687b6a20f2d6c87651058f7643543e0831521be058482f8c73034617e41ba90cf99f234ac842c5951eb539763c48e5d0f121ef471f824f0f6a0ee484287ba9cbb3d4472e8651219e44143b987baa20b438c3dd4e5d8ce239743b987ba9cbb1e2486682fb0f76365c8428e5d1a16434480990d51c0a1ee43da8c1121fd440e17787b8a203058c0b9905ea1ff363c80e507b9f762c94876907b16b143f60ac87b70e32351a87dc1bd037233da87cc7890f7a414c86690550f763b24871825521a21ed287bc125024e33da87ac36f0bf943ce21c8cf8a1e31eec877c52f212934463dd83ab2032393c64f8cbf1bde1f347428d10991b1c6464650ed8f822d8c7118fbf16ce2dd483050eb8f0a0c5c3e050e9965619c459650e794ee168c53c509f8f761ee408087b719ee12ec6828f5f088e427a86bd0d70e05417e14e905ea1cb1c9c87080e10f81438e3388d96a1c31f0439782ef1ed230fc67b8c09180f301c69d50df8f7643640a6909521b61edc65c8cbd0a7619b438c8e851bca3d6286ec5a10d71436e3dd8159212a1edc65a8cb90a761c647898f1b1efe0e946f28eaf0b2a178a86cc0f901f61edc6e2871921af1d1c38250d58f7e1a4c38884411b99434e0ab81550f9536e621b8f22a19f433c6dc50d18f120ee475990cf995e149a866c75f10b61d72865c4570e523aa4864cc791ebd319e6348c671b3e413c3db50c79c7e093c6d1836f0f694316702820aa1871f040d190c1841608547028c1f0a42322468f8c72a0ff14b483f508fa11e1f0285fc1591fce1edc67e8719217b166c2f18cd90c9142ee67e8ebf0b3642e640d85e0a02f3a0c80b50b79d06367c852d0a50a4d42d671f824f0bfa0de43da4cf58a6233f42998e830ce2429c8588cf50c0538be70290a5042233f43318e2ea16742c467e83ab214a19142958667106608540d187c0a163166c6678648a15f38fc12787b506f217f46cf83ab19da1912856c7bd0f6a093c6f38c470416363c61f8e51180e3aaa855c7b90e5e112c1bc8e3508f21eda854c7bb0a623afc38c87b6a13b14c484e50a78a6214b467e8ebf0b361c5438686490cba1f32852c3ab192e1912809c52f20253dce09487bb1a1614bc84a85291cc2113c6088c04981f110c3db4c058f760ebc1d690991eaa30146078f72a147166c6c686430cda19a466786030e461cb43e650a18e461cb47434e6d8f6e056473687ba9ee73aac67d8c3f1ee5427e73083a519f1427675f87190f6d426e3938fe51fe142661d783ad1e71425e1d78f38a12b1eec0ac8e6f087e1eda849c943128202e405f8cfaa1233c8c67c508f833a300265bccb71cdd420684087b4a11b05bc845c2e91e0d422608f8f24a10f156c73750858a4e14c4297908399fa36542d38654a10305b4787507f8a661f3283ecb0b163136ee02e8f3c98f731ac6338c7b1b7541ee74a8b4ea0f329dc2d18a78a0ef05b483ac0f9029141ce3de823b1c6606dc0d98eaaa0a3)))) (q (q (ReplayFast.packedGroup 6 0x43263de823b0ce2432463387bd047619c409487f7024a049c86687bb0632373c0a690d718ce1fdc3de823b0ce204a46e7814d0f76433461f86c10d8a43643dc90af091e38d41bc8e6521f130fe63387f70f7a08ec33881291b9e05348668319187e0c643dd90af01c2436407b82ef221e43da61fcde7181243dc61f81370f12082a86bc7c10d3a1c9c3c287810eb643643ca87b9215e123c6f38fd91812435c87b870d187e0854105806d0f6a0de47268e351ed638443618c1b0c9143268648159215240bc3dd50c99ee2052c33887bb0f721ef48578de7058632343db5067a0be31ca60dc5d50bfd43e63da90db80da3c3a6e7c7bb02b242a47f387b7212a10fc38c853f1e26373c86d83a506ba1e64695875aa15f093c3da87b9091e1cbc85783791c99319e63387730f75319e63387bd047619c411e823921f2341c81687bf1836419c3dc902321924334832814f0496432c3e0819f061608ec338902d0f7e432468390c1047619c481687bf047a08e488082ed18f6413c3db4ec7849643ec6f350cba1961ee268cd0691e3d41960ac90649d6735dc6b751018f823da47958d1f22023acc3da50c98f72341c3c487870f82092c0cf83150416085460f8c8918e61cbc68f90c91c69419e81687bf18d63dc40ac815520ce1eec3db83a50e32413c7b38f7f0c4a188c2968d3d1bfe34643cc90cd0eca1a743e082eb20be3b1a60dc7bd0496379c82a90cd0f121e1c3e0819f062a082c10a8c1b183e43ec6448c2b18e543e663387bd047619c487c90ef1ee2052c3dc8f030e521f0417687bb0f821ee411c90110f8240c429787890496067c88e5011a1c6092c0cf8edd041608547b48f2b2022307c6148c311ab2315c626853117e93b7618a830b21992fd60758cfd17ea198c1124c2d93da27d2877c7bb21de42fa87ccc670f7a08f411c90f90496379c82a90cd0f761e1c3e0819f062a082c10a8e051836307c87d8c2b185a31cc7b48c57189a0bac17382d71dba1ee4869814d17f2058c6ab80731a6a33841124f0398ce1ef411d86711e06319c82e87bd047619c487c824b1bce41540e890cd0f761e1c3c1877f0f820c54808852f214d3c0e78190a91ee21ee43de824b1bce06ec64687b6a23b0c5480850a9a1521eea633cc670ee61eea633c7bd0476319c305904f0f6d319e633872f0f7244743de823b0ce2403c7b89045a17e1eea633c7bd0476319c3de823b0ce244743dd90a9208a052c6ad87b921c642bc6f382c3191a42dc3de87bb1ab61ee488e867121c642bc6c88e60a16f42dc8528cfd1e8e33748588d8d0f3217fc1d2876506ee34aa852cc9b214941166ad87b9223a1ef411d8671201e42bc683902d0c160dc43df9045209a3b8c86682fb218616bc8628e0a9dc740b43df8d070f721e1c3c187c103460c541058215183e32246398d1f1dc638d463e84c70bc217742ca87151aca38441d286449ab71ef411d8671223a42a47b887bd0476403c305904f0f6d42a685f87b71c5f182c82750518f0e1f0482f81a3062a300288ec7bd047619c4634900f1e061cbc39687b91ee2436c84a85330f753c0e3de8d0b0f7614bc84a8f7102961ee42479031089639343c487871e0639941bc87c11c0a1ed418a824f1ca2311c6c7500fa01e1dcc3dd500fa01e447471f87bd047619c472e90cd20a20bec3dd8e2f2152149a684c16d0299403e80787730f75403e3c387c1062a1ef488e8e3f1bce08ec11e82391cba403c68487bf1ab61cbc87087b89ab71ef472e911d201e356c3c387c1062a38fc11d90d90ce21eec67a90bf216605340b687b5103e442c2ff4d5b9b221ee266ec7bd047619c46cf8cfd0b3642c46c686490bc217fc1f68cdd1a5e0de41bb8d5b1f8e3f141b54d918f7a34243df87870f820c5471f8de7047619c411e82390f7633d471790bf216637b468f8d9105760b0c794814d22021ed440f85ff1b3e3b941d58e4f105a1eda6c8cc8d0f6d403e3de823b0ce2403c3c387c10e5e1ee418a9037182217ac3918d0b0efe1e0c3dd90db0a5e1edc38c9113087e17747378e4f1a5e156c6c88dff0cee1ed2846ceaf1b71403e68587870f820c5471f87bb0a5e403c3dd852f0f7a08ec3c1877f206e1e1c3e083151c7e08f411c908d21be05b40b087b520be207c33b8c01034617fc30490870f6d403e3dc844b1e0638148078c47207a32ac3da8d8f1ca239947268cb31aca0e947274cab8f72207c1db8d651c99421e889843f210e37fa81ec6a72109447672e911d207a32ac3b987ba9957447472e8cab215a1ef472e911d195634243df87870f820c546f3823b047a08e487087bd1cba4474655823b0ce21e1c3e083150f76427485986032212367a856ce610f7140f6703903d0ee61eea81ec7bd047619c486682fb0f764144717903d0a4d414686687bb05f61ef411e82391a16404c82890310f8238143dc90ad211a433a7a3cd9f19fa42c430150ff962233845894e618e5e1ef43c387c1062a1dfc3c1823b0ce21eec85390b30c06367c77283ab1c9e20b43db50e18f761f04177908d0ce238bc84e90bf1bda347c794905f02c2053407987b721c21c6460d8ebf1d8239841084cad992e32443224e618cce191264dcca319361912655c7870f82342c65587bd1cc21e1c3e082ef0e460c5411d903718224234685877f0f0619c411e82390f76) (q (ReplayFast.packedGroup 6 0x3f6464687b9024e049409f90e520a21dcc3dd5051825243343db815502ae38fc87890510c0634446cf4d398f7a319c7a8824f0f6a093412290a30f6e05540ab901520a638fc69c90a30f76319c80a8f370ee61ef482987270f820bbc7a8824d048a05540ab905f049e1ed43db87bb1c7e38cc8788ce31d1e41cc0db81b3219a0c547948d1f1856344467b8d011b3e18041b7837519fa34ac6d88e4e9d1f055c0aa872719c643c43e082ef0e5e1ed409f81410f76056471f8f390c02399469d8d1f1d1e0ecc2988dec9d1f050439787270f820bbc09f8e651a76347c71c836f0f6e1c643dd8e8f21e21edc3dd81590efe0dbc38c87230e5a3afc850866d0cd23a142958e1507fe3d8a747d0a10a513cde3dd87731e6d34e63dc872f08f23aa2635cb691f8641845ba8b771c462d845b250c79b3e17f4301836f1fe23b92743c1b7036643da772cee50f813aa61bc85f91ff63aa471a8e590f82347c18a90669c9f33e4662c5911eb53ce63dd85ed1d06367c64c8f669e6f428c3db87bd18ce3d440aa8157202a414c878824d048a1eec71f909b19c6180c6888d9e99c71f0482f90510346433417d8c00a1471ef46338f511c7e428c0a790531ee21ee48118e3302960b0c3978e2519c605a43da83791ff617f40a5814f02d23dc43dc87b506f23264676902305861cbc71285d70baa191a76fcd1f06321b0c3e090678346419a64ccc9919223c22671c7b90e5e38fc12790b50f6a0de47fd8e5907663c24671841b1dbe1eda851c7bd18ce38cc85187f7024a049c0a68fd91e6e03ec3db871921ca389279bc7b9191a1eda851d0a30ee61eea872c72721ca0c4c3e04e0196ca2dca726c9c50242271a72ec7c101ae0a846e550a38f7a319c7a8824f0f6a414c71f8e332146397438c87b6a1471ee439790b506f217e43da87b906f21cbc71f90a30f72393423c87b6a147367c72c83b30f0e3c243e08c9f062a068c6f68d1f1ed20aec64687b6a1a33bcc4d88d7c9cbb397483990cd0f7a319c71987bb036a3d4412787b520a638fc0e490d10f6e428c391877f0f061eec84c8c050a6214b428a8e851c0233f42cd864b0cba3cdc6ff50a38f6e1eec71290a3075e0eac1d28d611e72367c75783ef0c0633142f250a38efe1eec60285310a5a3a0c2fe836f214633f2688c7bb0a620eac6024f598f7615542968f6e9e6f1e5468b4e018f6a0dbc7008f369cbb397438c87b69dcb068c82f8c009cbb1ef46338f51049e1ed471f87bb21a21edc72e8ee50f7a319c3dd87b71ea2093c72e90d11c7e1dfc7ac4ee59ca61eec7ac90470a663b9288dcaf916122c527acc7bb1eb20d8c7728e8321413d6639690471eb21e5488d4ee59a5e4264602c7bb1eca20b47b34e5d8f761edc3de8c671ea2093c82990d121361f043da90151c7e38cc72e87bb0f6e319c7a890d11c7e1e0c3bf8c051a5e411c7ac8d9f0c121e54772882d1a2130163de8c6720a63d4471f824f0f6a1eec86887830f6e426460287951c9d30163c187bb0f6a426468b8e4e9cbb4334095812d05f63f646088e251ca617f4301836f0346397460082a1208e125c24c8c051e253d663dd90471a2e367c6f285551dc9393e727882d1dca3d9c6cf8e7d208e413c24d8f591d0d393e3dd90990efe1e0c3da8e4f218e3c4c7b28c6b18de181424e8e871cfa3d62729cd9f1d06394a7cdcf9b1a723a3a868d0d120623c2c39790d90299431e8238d9f0c123442785c7bd18ce3d4412787b520a638fc86890310e5e0de4087810d0f0e17e43e081a3062a3da2727c7bb0f6a42647278f130a62145467e8f0b06de0f9c79bcf0908423cda80ac7bb0f7e1c443498dcd08861eda84dc24f0f6a38fc84d9015218d358669783651e71303e60787baa2371ed42f6911a9a6f34dc6978d60a1a31ee43de8c671ea2093c3da8e3321a23dcc633877f0f0638cc87887b70f7614bc38c9097087e444c0e48d2f20ca39ba7b9d0cd05f63dcc81b501f95762b2a7dbc9c5099a271a6e4c7c11b922bfc5858fb6a12f1eec297843f1cde3d942ac90969aa715646a950658ab637948234dcf8dfa1bdc3ad50bf8dd61ba43ad4ec79622088c58950c98f6e1efc38990c89903320470b50c98f6e1eec3df86931cea110c2988cd720da33f2633c7bd18ce4324763824b1bce42fc3b987baa17f08ec33890bf0f72408c0dd8dcf0e52389438c87b69b9f08ec33890bf0f72408c6e7906504961f0480f8313033e08ec33887bf1b2a40b47c28ee7042a198c7155065a0ca41126e7cdcf0ee61eea6e7c23b0ce242fc3dc8dcf1a92407c81b4d498f721ca46a487b69b9f43f43dd501f8f82067c189823b0ce242fc3dc824b203e08f411c814f02d6417c3978dcf0272082c87587baa17f42fc3b987ba9b2b08ec33887bf206e40b46ca8f84a1d7053c0b5823b0ce242fc3dc9023203e08f411c87c121d6435c3e0814f02d21ed40b5814b047619c485f87b92046407c11e823906da0dcc871903720be30fc3e087b9204603fc15e87b7213e12ec6808f5f1a56347c2238f2719f206848424c3f9c4a1c643db50d79c9a38d48718d1f205a373c82f87bea1d743ac18690cc9b9f1f0463987ff1e5142fe7b8816702b205243db87bb01f61c6484a90bf20670d8c819904ea12b1eec3db8159212a10fc65c8f1a9d8f1ef409281271d8d432686487730f75) (ReplayFast.packedGroup 6 0x380a828c4bf20a12ff62b6854a97ff2ffc5fe89431282424c05687b321d61ed2720ce231c821f027adcdd10b323d6a870cad710122b6263ec3790bf9382e19587bca18b02a421587b2a187149c41885249dc71dec3dd504d8f6a05a477750b188861c4c7134ca9907232a266ed05f016e02f46444c49989233ea7a3ca011daa282450f4d498f6e0d946a450a58f820b747938801214d41863d9891920c139863dd852f18093c1605280a71e0a363a80ac2c920293b3e5118ecf140228226c8c37708ee0d646b34eed88ee3bb27bec4771ef942de22287b69ab740445ac500f8f820b747b450a78f820b74794505d855a1b643e04ce18f76034c3db854d1e2534d62788d578f121d925fcc06d04213e0e21f8cfc995b32b47c14bf58a9e0eb47a74c5789ce1dcc3b24d599a0e087467d4c319b1e3482647c7731e25332638c870a983b351460e8f0e988f3ef468e8c4719f531d663a8cc9191d33667668adc9bbf178c6ef8cd919f930a63c387589f7b1ed405080651ddd43963dc856921c9409e16390269bc310446f04f8d814a029c3e54f9781aa3d0a626cc4d19f53ee63db84430e263c62805c571201541867cd8d7919c624b26fbc3dd09020dd47fb4dab86523f6a61bcc39186e36aa635cd0b19f93b6633586730f9942863b990a09f873f0c76c8c6a9f871efc76c8b691f8637dc83050ed9db243b2874d0e91f71349676c8d249bc743a46f14d3f9a7e3e5a74fd0e71d3d35d68738d749a87439c6a14fa7a1ce3e9a6bdcd3f1af53e6669f8f989a6f34fc69b8f8c9f1334fc69b8f889ad334fc69b8d689af334fc69b8d789f3734fc69b8f9a9d4334fc69b8ea114153e7686c8f9c9f233b647c84da19db236827caced91f29357676c8d5c9d333b6474c5063a0c63ef27ddd0631f753a568748e949abf43a45948d5ea23b418c5a65011a0c62d3a781c3d707b233e2877c6731e2931ee1eb83d91a55440607980f719ed430667c90af0b2a1902865c3d3091a400a854c0ff020233da60dc24b1bcd376e0d18ddaa10b16b48424e118c8620fc32250af8c5218ac67c4f5f86f21cd42fc509f8432087c3e54c3f875e1eea871c3310f3a3dc286bc1b3036e33da7f9c79d1fe53ade75b87bca1d7250c20c89409bef2dd45bb8df716c62d926a4c5591e3134b669b8d3f1a5a39546b48ef313613b5e76b8acb156a2aea822c9c509a21eda715c5c30b8e33e2773c4e10f753e1638c906a9b2b0cc41948e44a06f171438250658db20abc3e050978f7a06d47c5c23b1bf337e46eb4d318b32389a86ccd3f133a4364698506396921aac5a54d3f8f6e34fc3dd4ed99db21f045ca90631f153dce33a87b2a1b335ec7cc4f0b85b60b12818c7c1033e0b6c7b44f6382b2303c7894e15806a329c7994e479c8e1f02727c7bb0a62393c6024ded85de0b743814e4f9922149a6d9c0f901f61c0272cc7b50766396429083751b6530ae3c3869d0ec93a3e17782dd0e11338e4a180a912813c260cf824b04293c063db84bf08f23c0271eccf91c7a11546d84c9f8f124332863c789062a0852821c3b3208542862d183ad0c81422665380331e65372616e82c49c6f0edc71b4e8b8f6615641b28ddc9c0f1e0c70350b584961cbc85a4f8b8e5e1ee274dc7bb0a5e110473750798e3237026e9c7b70e3e110c6e94f399da21ee407086010c0639941778d3a9dcb1c547bf4ed18e5e0de42fc4cd38bba334c2ed4d478f6e11e46a34d738ab21eda65acf13196a3d9a81fc7bb0ab240fa641cc8318fe3d326f4cde90f71426e6448dca992b018c6dd4edf860e31ca79bc535180931ce181830098131ef40dd902384963b22837cd9f20de33f2754cf691e52066461a8cfa9a9b1ee425d844b1a9942ee6cf90ba9a73367c67e859d0bc542e685c85e2a1470c341804d478f6e12ec21f8d4710363d7280ac2c70f9541d60b3907498cf1ef46338f511c66414c71f9015214605640ab81550f761edc69c8ea9049e091412687b5204609341228167029203cc07c8c091a6631cc34e87270e321c12639c7bb0f820c4c070905f18e6423c1038cf71e7a04ec1d787fb1e6d408e3dc90230e5e42d41bc85f91ff638d47b58edf193212f47038c951ece1db43b48de49d53428c0aa8157202a1ef463390531ea238fc75487bb0ee6428c0ac8a3f14521eec76a8a0113d627743db8d3f133a35ec7cc8d370f7a24146338f51049e24b47cd8d8113aa279c4fc8a0d144228d46c38d311f3a3e846a0905321361cbc4d88d7d13a227944fa8a09143e28c46c28d731da2405439387c105de3974122824d02aa055c82f90631a722b1c71f8e3316562d245908aeb21e23b74608908f1dca3ca4600909301ba08241038b051e7241e40db81b51aea33dc5be8ac11e7a017c5678af5010601747498fa919aa246467d8b551c9a3a6c7c58abd15963a2c56f8af115de37245d383010606434c16690889e731ed479c860106de0dd438c87bb214240f47b390c71cdd3aa63dc90230e5e093c122824d1d521ed264acc95193e3c22833c7c10626419a79bc7731ecd414625d8cfca1cb12f47b5508983ce4222863c3a521e5426e3de8c671ea2428c80a905321361dcc3dd509b849e1ed412682450f6e1eec0aa81571c7e43c484d87c11dba34448634d39a1461edc80a87bd18ce414c7198f51048a093469c8125024e))) (q (ReplayFast.packedGroup 6 0x37243e0917b0f6e400c3dd87730f720ac415b82bb057a0ae46e487c10dfa30aa801c4df0b8a400c8428fcb1c7946763da90770f3a120c6644fff83da08ec7ff503b8c5618a48578cff2075466e8bf8cf8999317146644fe989e23fa28bfccff1c59392e3db83650e32392a798cf311e5e3b8c8bf4d9198b63642640c7b706be32041fe51998f761de48cbc443195146563db84bf06be385a691c3ad0ef2348a72dc6751c653ba633a8dd6a0570eb48154da19b423ba472d4d5996222c4c7638d5921fd38de1d18e36999f16843204ebfa08e0d8475f50db849e436a8b8c6f50df61d6a6c9c66f0f760eb46ee8361196a364c8b8859b2316333c3254c878cea321a60dd107183540ee81d8e2ca327363464d8cfca323137c3c390cca183432c860518f8cde430289fd13f19f9463627484ed2181462e2ff881f0c05400e1ba90029f97137471b4d2d8c2633f28a0c161029943b685b8f2e9d6714c4297907f0c2233f272dcd151cb63aca7c9cf931cb53f0e18183050f9545f68be87bc990f1ef41278c869aab39946aa5173a2e6439c7e190ed228145be8b789051a5944be8978fca9f5f44bc7d74cd5a25e335269bc90522de34da7c4c90522de3e226b4c90522de35a27cdc9051f3539568b78e549d4345bc4828ea09f3b45bc7ce50d9a2de43644f489fe9a2b45cc68a4e5ba2e6396a8c4d12f15dd461e8b789e6a30b45bc4f24da9a25e2bc2815c66f205544fe2d48ff1103e17fa693cd27227d37be6f78da91bc9460e6c68deaa30309546f3505b8a5e416a89fcf671ede3b8c89f517fa16e3c4a8bec24f1c3945ee355869d1b921f028bccd1f206144de1899136a2ef45bc482899d1ad13a067408f98a2eb1a7477d4c498ee2443271cc7110d261c02609c56d09b23faa605cc0b182638e2612cc25182a3122870d0e1158d45ce8b987c117721e2c5dd517397720c545dd4ecf941e3b3a8b8c7bb0c0a182c6cf83a71b2737ac6cccd991032364a65bccbd196d43ce1ac90f29bd73c4c6f58f66a2df276c77389dca2db1ef411d8e329d3f093c3da4d5b9ab62d9a6b8cd711d3d45ae2d485fea2d31ef47a988071ea141864a18941084a108c3e64d79920a35e483051679afe2b3a8b2c66f075a18fa875c5cb0b9a33e278bc7bf0e223c5a6bccd791f3643ac49751638f7a091c8b0c2391bad31ae10e866318d5457e6fe8edca2bb3e6450f8a3097f72b5c5fd8ad8a2b345643ac4d85982a39427e6cee11f99456e1d6915a9f333e646c24e9f9f323a7a6c3cf991b0d3e967cc8fa49a833e646a0515b8ee619028acc83b0ec531ae6358cfaa2af06547a551558d3a1c9c38451538f760eb481d515182ce0522799c03b1e65453e1939074a09b01b4826514d99ae32f467e4c1f842a307c105514b86ca1eda7a7c7b30cde0d947a751498ee6189c3ae4d6598ca31843dc83791ac9451e34b90de985b28847678ed5185938261858e08a0cb367c75f8363208d417682e906519f53f163dc83711f8945164e284d5138d450e56b861d15b145065a98b569ebb3d7440d8f1aa27f3d1485bd0b70f7544f63dd83a509da3c4a7b5c371097e3daa89dcd0d19f9402e273900aa273317463084730876114484851378f82038480751359a3e36c2899c4e909da33e279fc43f0a5e12ec79f4c2b89be30aa7ccca3f1d4628f2831d0631f3244c44dc4f999f32274a898c9c5138e26c43fa89aea25f2bac8838ae8a207440c39387c0a25b1eec3b88f12a2570f6480150919fae4242788c7bf0886168478888551c4d44a620e842119f9449e2e48e32a24b1c2441b86fea2471eec3b984df180934763da824f1a3944863e08e4705d6067c4078f2ca0771eec3b9855909d240ea731ce6302993f3665a8cfc9acb1ee46b28e349fd31e742b683d51fd13b4e58a8b171da62c147e64dc18e5e3702883c1f10f79364670c8d909f3f1dbc6ba506b8e2641aa7d1cfa31f3e285450b8a0d0ff62802882c7bf0ee2389a6b5c7bb0ee240626bac75b107a1d8a808c3db07ba34aa817d02f0f75432675190c89fdf3fbc3dd4d5f9abe40427ddcd5f1f7536166c28d74a0c73e644ea5011a022418a873d01116b5350e6a190e71ad62b126b1cd43158135fe6a18abea2071cec8814ea38f6e15743dd4ea99d521f027adcc631eb53f9e7f387ba9aaf189c6ab4dab866236aa607c159181e3c6a842c5c32109447e3de824b035e3d4a78cc159181e3c6281ec5cb207941ce3fc90729e1b13941d28f0c9d8b1f041868ec4a1971734865510b98ca442a7bec3731ef92fee3098bfb0c3a31aa776c35d1dd9312e09381ef1ef539de13881eb033a39da622c7c1188a312c1484f2389c610e423e8f22a08b41144e34d819a7e360279dcead0ada36ba669c71919a544562d087110bb542ae16782cd0f95445e3b9875ea21b139c3ad507b86c2178281dc4391e25433e3dd83ad0ab23a4a74acb251d2944261bc8e34a13b03dc856c03f1e6532ce31387731957137c64f508788a2437e21e8f229b2b1a746ca50cb86e6432a7e2c4bf1ec13ee63bb8f149b73111c6dc50a38252428a6abc77309be355a654c7bb19523c4a858c7b70f7e42c47dc84851ba13f1e85887bea217318462e84db1c7940a62d09028a1671ed477787e11ca143a68748fba9bc72c5488ed11d1646378a67ac9c50246271a701c7b50082) (q (ReplayFast.packedGroup 6 0x3b543dd52018f7634dc76a8d70a3ff36048d051fd865a1ef28fdc5a10bb536460dc8d909f932b1c7668fc89d67183c7594fff836a3ffa686cd0d20b539263558e48a3f31ef47ec917ca3ef08e482f4e4984de39228fac23b223d47ce7cc91f193ea3d1a6cac7871b293afe2e28ebea30728048c14ddf8cde456a6c4c3b30a55345668a8d889ca301947284e819daa3a02895c377225532666cf913ea0770eac81d4ced99da32647085111a222377c3244ff19b3e3fc41b78da2a3df358c5674d0f9a1e1f326b7c4d920b63dba654c3ad0a9e32a26c1cd83238935de6bb8d6ea3db3d1c7cc5129928644a44a0519f957a467a5fac7b30cde0d6c5fa4d238f76138c2a78d22a3d73e6c6be51e9959e479e5709186a33f2b3c5708da91f62467a8b9c5c91bf140164a190051281467e5659187233e2c2c8b951838f7627ac76a91829d3b2ad474e51e58b5640f28f1c037191147866ed8c009d3b3a74766919e9f5f142c2844e1d8f7a092c70e50558f7a1fe482a4fe98aa23fa289ccc6509e644e26a1c7bd065a425a7d2cfa51a8535066a08d429f4f3e947d34d6d9a823e9a68acd151ad935de68a8d769b5336a47d751df9b522bfa8c3cda915f9418e83191869b0f28dc6c3518593a246128eec3150f161f027f3cd8d1fcd46260f69188a31b20ec8c651cda39a1ef28d7d1af0f793a4e74987b4a2c345843de5137a26e1f027adcc5f1eb5476e7738130a0833a8c0ad51cba3961ef286fc69121bd3f2e1d08fca9b3336643d94db988e636e26e5cdcb0f8137de2e38df6a07b18a481e51b7928625048db9092995f32bc82051d983263d2a876d0ed1edd475e2b584d90a9547563de81ed235d474e50f8e80a3a314f467e4bf597ea1eca7dcc66f0e2a3ee28e7ce551b053ee62af8fb89b4302a46904d259d3234946d051cd835e408a859cd8f216542fe19490bea39707b41948f4ea39334ac88651c78d5609bc88651c59daa287a8e1cca30c953e2e7c587bca183359486050ef8f2a1c542af90eea38315d463351bf80d2435a6b2c7b90aea35928dec943016625028ddc3ab0cce3842786c3b71e1944363ce910ca3730cc419487730eb5415612590551c3934a64138d28a36f343489451b5875a3cd28d9c24f1ea52fe61278bf8a36301b40bb8f0ea237446c88e51af849e3d42873d0e716cd42fe12581af217d46261ea8e9f1d6d3d3e7a787bc9a5b2b5c30b8ad8a1bf136c86f514395ae2b648a18d2c99b333648c451ad9596467a6b2c4511ac93df61278f7ca3572c4458991a9843608843e551a7817633726fec6a71bfa38dc695517396322be474a8b091abe378c8b951a5946a361a8d1c7bd0662093c6a58eb6a343273c8c24f9f8d263e7a8cfcadd23113e2e0d78f8aa00735f472a5023a0461ef27bec06904153afe3378ebe9bab39544fb4f878ae244226c9ce551f1d31ae5888b131d8e31aa7a7c24f1d6d31ae3338c6aa3073e3c6b85079a23a2aec58a8acb161232b656e918915f1333e3b78cce9e2f168478b4f0b9a1a3a327ccca311f31313672a89f71411307e10a8c1f18993bd60368ef49b23066c7a54e9380d23c3a75fcd9f1d7d392672487be9bf337e43de4f6b9ed61ee2769cafb16122bd476950df88aa437a640c065216537be2418cc89c6338c46f7517b887e3dba615c773185542fe0f6823b046d3a2e3df912f8b421c443bc8e2698af1a743ce878518ad3f267e4912e9c7b42dc7b74c9b8f760eac64d8c04a07719647085161848a4582886c7732219321e85e8cfc9d231eec3bc8e909a4f1eec3b983ad05760ae469382dd0f72321c3db87bb075a454c81d82bb0572395c3de8e3d1dd23a2a643c7b51a9e321c26f87b708f21eec2ac82bb057245f46c68fe7217e4652693c7bb0ee60aec15c87c11a4e353c8be91909a4f1f0434e87b722a640ec3da83d31cae42bc8424fe78f76156481f8fe719f938f615c82bb20761ef477487b70e320f9471e500b8f3a402a81dc66f20753ba672d880b1dd140ee3db903b0ab21eea81dc7bd0f6e40ec86782b705621eec1d68f311a4e45ec3b9903f22a611e415d82b9190240ec8bd87b722a611e415c91031d26364474982bd05720adc15d82b11e161f0434e917b20761eec3b983ad0f6e11e48818cad20f21bac8ca836523060ff26c8cd911e9e3a4c6564f4f9e9e1ba43758479220633227a7c3790f6e1eec3b983ad207e454c8ca8f4f19f2364c1b28e5f212e3e1a640c7b5049e353c8be8c810d3a1ba43e09195051a0a2c6c88d2b1a3638146ea86449d271edc8a9917b0c5642bc7498f7c995b1edc81d87bb0ee60eb481f917b08f21bb47499195195a400a81dc7bb0f6e45ec8a98d9122660ae438c8f4f875a1edc1b28f4f1c7b425c6df4f4582d20522749c7b722a643aa8cec767219933162d28cc4a2f71edc15b82b105760af415c87b922f61ef43dd83ad0ee646747738e93207e3bf46938f4505f238f43dd83ad0f6e454c81d919d0f760eb43db8ee71d260adc1588efd1e8a0be469387730f720b8c15d82bd057237243e0917b22061d6c86691710f321e54375877d1b260d946f790970bb938f63da824f1902441c7644c818ee60eb43ad8dcf0dd632048c950039b1a33f28cec7b9057a0ae415882bb22f61edc881919d0f760eb43db915320761eec1d687b905620adc15d82bd0572) (ReplayFast.packedGroup 6 0x3f8c1b18e1ea27f110c7ea912c9d3f487c74f913ea027441c3de81b51c653f5e7eb8d430f66404c3da90cf1a861ecc314862b226613a467f8e2c9faf137c2d0871f08863f5c38f86290c561dc489c87711a2144e689c8cf91c560d748fd90470c6a3fba7ebc7b91fae0d742e38e1f208e18d47419238a43f1ecc8128559075a20ac9174fd78f82168438f862b08861dc48578fd7243e1ae413682a3226a4292809d01323fa1f0431387bd0c52441c31584430ee2093c7a78de722d217240e081bf1ee61c7c2d08d9d205248cc3d9835d215e3f5c8998d030d7233dc0348f771c7634e46dc8cbd0f7239b407c8d08a02747f43de910708861dc4273854d0d26404c84387b5235e325c6a78f730b921c7c2d08d9d21721ae43029018a10f1a4c31586291ff2139c3e084430ee21c7c2d08df71b9a1ae4857909104da0a8c68f90a5210e1ee2809d0130f6544fe3d990290b92379a809c4e7219d374e3db83651ba53f967f290131ca644fa5fbc02f17ed4a3e3de81ed20e52ff62788bfca51b3aac180528b890611e469991510f714a263938704a50f1c9c70c87049a3304a48f8c7bb13d647c27abc1571ead49be349926ea0a31edc23c90511a314a163dd8773075a3d9a941cead0ad60532915c629245549be3b8926ea5031c8c396907e9e473c8c21c85111edd49fe8238e830a5148563e0826d05ba39743da8c11242a363c93ec0371a4149ee0da921aa4f31ef40da916ca20b1c7c8824f1984ba3bc287ac60b21e9426e3e0826d2135335e3df84430e26335a7aac7b31eaa3cd46978f18a4ef1c4c60752758d3a1c9c37f5105a20a1efa939d0f720e93c3e3ce8d2b223144a618f8c6ca4af495c2f14c6d849a3c1a7e7c7c1033e3f3a801cd79200545be8b787b698df31bc6368ce322521ed2788c27504ee1f043db8f110f75415e732837920ae3c3a938cea30a9e052a856d063133a35ea750c6710481444611d91109f5f136c7d74dc18b8a3702740ce810f7537be3ce8deea11b31848464d699ad23a825fbcbf721593c6e78d87b6a06b40d43db51f9864e47e292ecc6524b93c8679087bea46f441c91b5209a4121ef2724c2771c9144ae244912a98af189c62b526f8ec2214c3ad4c9583ea04b464a523d9d5a48f278ac7211e2942163149084a1df1db48774dad9ee636b279bcc3f0ee6137c79b4ef59dea1ed26dad1030e4e1f041898db4a4db440c712526ba1ee41d2934c7b502ee3472933c7c106263042923c439248d49960cc80d91b1d498e38c84791c4934763da806d1a3931263498c48a4c31cbc66451a7a0da406291fc7c11e561fc4793525d8f6e3abc38c925c9e93182c7a44e5592321ecc49687b51caa45bc4e289c71f6e48fc8db4ee19dc21eea66eccdd234e02d46444ccd999633342ef525f8f6e497621c8d48a4b31ef41969258a4b71ed412a8041183949660dd9180a11b112484652579032177a770c3a71dc149560b49253a1ee0522606cebd181a34ea69ecd3d0e05434686887b69e43110c3b88f20a4a320f428b8e6ea233120c88c4e919d221eea8c0d1810f79400e4d787b90f6e26747799002a49f179c2f2524d83f62c42925c7b5014e09247775249864a1ef2918c7c1246233ea6e0cd2b0e323702923c54d191d48563e08cfb19124852922c2a31801323e64787baa4871ed467b803b1a41490607081770275441622191049b7701846dd4e518f6a02847284cb79a3e149280cd019196e33f269ec8570e0148d691a861f1a7942b688090ac985b27d45078c2ca32f1eec2ac9196a47f130c08e87b8a4330c4c10b51c58f3a1efc34991fd0c5218ac75387111ce53c5e78b87be9d4335e469f89b9234227dc75091c50f7544de3e0819d04f244da687c35d215d325e3de9107047648da648cc91192e3842888c671222146a633091a90cca343a83dc60b20f5446e57a8b1322353a067c48e8099031ed40508c809f932ad47e44f73847e3dca8ccc7bb074a4662726c9c5138e1edc77987b91c9a486291ece05080e3c3a614c4f1185148ee18e83230f9548e63dd87711ec935163da8c8920be00dc0b280af1a8948de3de824f22d13d6e8758f5b19f13c4678887bea46b41fc3108d3ca4671c7c8fd52319912065c795522f8f6619bc1b28f4ca4571dbc9154def9a5637ba916c3651c2d3dd61878f74a4573f5c3ad4e698b8a39a26c8c1eb1b2148a666a8fb09e2b154c78a4e91874a3a42913cfb7228a33f282cc16120b13c7e25f8f1e9b2f1dcc6cb50298cde40a2788c7791e2132e686981529e371eec21f8f1b19723dba6b7c43f1add3c463df871f1e21489633783651c3d488e06e8d4aa4433fa43d9521f8f7e1c7c21d869b1b9948763e080e1214d486e07c832d0589486608e8cfa9c4f1efc38986931c4d3c563368f14a22f139c88b4f158f2e1dac78a4e018f822d8c7118e00a42f0a0c795521381fa484a868c99d21a1485606b90a6a1a336048d090d12309484e07a8cf6a423010412a860d03b534d63498d34a41f441c8114d8393d627d46c187baa10b1a8c842520d8ebe21643ad4c478f6a05dc036824f188d32a665487baa417287c6c34faf8ef210f47d79146a33f14c473851e99afe47a28c1caf52306467a5fac7b307b22fd28ffcd7923fd482611c824522d1481e3aa87510dfd45964279164a40b2b846d452039ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e140e081bf1d563b6c7a88f731ff21d343ab885101f241d40a48ead0e3242347279064a40f37043dc4cf39db61edc23f87bd049a09147fc8edb0f6e1d543a8862b220e33cc903812d0f76454c74f8db70f661efc68f8e0908aa09d465752078eaa1edc76d9207220e1ef431587510eaa1edc76d8ff919e6340c7ec8e33049a091468f8e09194a1eec8a98e9f0f661efc788823d08aa1f046578eff0f7203e470d90a6a40f36dc3dd4e1ba042417a657cedf195e31746e04caf8f723dc4923d03921a533ce38c8e729ff33b6c68187b70eaa1d5c3a887bd0c5618a48838ff919e61eec9238e9f1b6e30fc3df8d1f1c1232bc93c823b20e645b475b8e1b21ae49d49038f3d0f82440c103826f1ed132be3db8edb0eae491c31a85c5195d33ce3db8edb22a61eca657c62b0c521edc7fc87550eae1eec9238db70a9a0eac31c8caf19e53b6e3158e190c521edc75790af0eaa1d5c3a888510f763b6c3158629215e33fc3db87510eaa38648e587b51c5a1ecc6a18f849db70d7438c8cc91a2e411c3968e31180a480e31a86391d613e267c4920299bf38c46024d61a2060aec71250a383da428a7aecf5d0f6d3c1e0bd82611e0d47d68fa87bc9c3f1ef40f692491811452e38d914b1c3d33ce6cf90b8a31346243de51c38ce24752896cfb7228a42ea923d2470f75366e0f68d9a9e971c6c16585e2a42f485c7a54fc5a3ba0c2c3ae4e3789ea38da7b5cf6b10623f12748cd77065e34528e2c6ad238949de2288db69e6f3cdc09d4feda2a638b2668cb110cc22c4a660c627222d3e66032909f013e083405583090f953eae3378cd2a2ff1a9c69586a922fd377e2c78ddea33b1dfc8ce4f618d2639ca658c7b9135e3bcc7544e0d985a46928a6d14d1c1932ee65d8cb11ec13e1e7c387b8a3c71ef47b990529f7b1ed414f82a11b1e093c6908fbd23c5400e8018f8e9b0b36140ed4fa99f523eac8708ace9afb35e46be4f059b1e3c140cc8c00a3c30284032809ea0f741ec305836123c134665148d191f313af63de8fd91d913aa64dc91a09f2f09cc7cb4c0d981a3aa475e4cbf82be05ac3e54cbd865a353a8fbc23d23ed41363da824f2099334e1b28cd299df2834510522d8e3248b279fc44b1e7d46b65638ecd2359442639791089cab35f472a4cf1875a0ff27b2c2451e8134ee69d87b89a6b1e7469a51138f72037469dc2eb1a7547463db83651e39336e3ce8e389dcb1eec2738e6e9e0f0bc47834dbd8cde36f2884d1090f713e361d38d989a931c7c2218d489f2f03447cb4f0b97fe3edc7858e4c9a4f0b2c69382c4a3b306348ec5157831a455a782cf05054e0aac7c651e1908217726d1c6011b464782887d10f0f8147ee3e082d1053648fa82ec7c119f630440cc87bf1e561dbc349905d1e2d366e1858d9aa05b1c9c39787c10f7206746da502989be17143b890290f6640b4338866d0cd247ec81687711d3e3b942d086931b3a168422186b919d2336c8e8911308860eac7b2511399fa1b9c8898e84a3f7411c82791fb0ee23a7c3d98ee50b42110c34986b919e233bc65e8d2f0d263a7c2218cbf0a7a330467e8cd11fda49dc7488eaea4ef49dc84c912c99df1f34371905aa3f734bc2218e6d21323d928e8cce919b633c465e91d11d0940b63b88e9f20523b942d084430d261ae481691fb2172336c6778cbd19fa0eac8e14cef8b421dc422186930d723a7c6778c3f0f6633cc6b08cdf1db61ef26b0ce6d1ac133ce3b88cf30b42110c34986b919b63a7c67783ab19fa1b9c67487cd0b421dc422186930d72336c8898cfc9dcb1a4c3cc87830ec933ce68b8cf31dc933be674864b0a1233bc66f8da49d3f3a7c314862b1d5e1a4c38985c50e0a1dc42218fd70b421ae4672906b0f321d3c73d909119e238c482390b906ba19a431a8da7215d424674f86290c561a4c2e28771088641ac3a7909107563d92848c6291d3e18ac34985c520d63abc389874f0ee23f5c2d08d9d08861ae484884430c6a3d92848d0bb1d6232c48484fd7a20e189c74f8fd70b8a18a43158eaf0d261c4c382906b0e9e1ef41989013219e24646bc8d3f20c643643a88ba722061e6473d8a2916fa2c1459084430ee245b47a791cd0476303c34e862b220e18a4757916d0b924a22607ceb70f6a24b45638e3f1cf21cbc3dc89b121a227ec7d18c0f1d0e27ac6888f5913ea30b47658f47234a3e647d28d63159e3ea491c8e87036e1f0448c8713088614bc83f91432306107c212905b1eaa167c66b8c190d72435c7fa82a32271460e4a19177230548e691c8e7503924262607cf711d46303c73a8f63212a35ac8368cc1187e18e431a863319fa3d5435c8cf119b6384a89cc0dd1b95384e70987cca0273a7c314862b0d261714835874f219e1eca7ebce9f0d261e747614e9fa3fa441c74f871f1fae1a3c3b884430b421ae43de90131ee618a411d91390c7e387c1ae836322663f8c65192389d3f487c3da8f811d3d404e7eb868f0f7a441c221877120261c7c2d086b90da21b4c89f8ea30a9a156c2aa91af1bf23d442e481c1037e38fc6ce8fe321be1ed48838c090c5218ac3348e851cce3d7c07c926b1faa05347568e58a1bf387c1ae849921be42ba89fcfd720261c7c34787710886168435c9139227d3d7e39987b906f23d7c2bd86bf1bd13a7e74f87bca273168438f83ab0c6a) (q (ReplayFast.packedGroup 6 0x32246c287bd065a0c4c8188d1f1ff21ee471a872f22123e1c756901b056a0a046c88e1524a5406e3e082db04da47ec3de832d058a47ec3de824b200e0cb46f34d858f6a096c01c806d1b0938560808e14a3f706ec3de4fcf8f820c4c7fc87b90f7a38d4125806705b609b47e791fb0f6a406c92c803d1a9538d623c87b6a3f71f041898ff90f720de413690311a3e47ec2b88e350de21ef412581bb0f82067c1368cf305b60cb48518c1b221a1eea8fdc7bd049606ec3e082db033e09b47e891fb06260cb43db87bb243e45847648cbf200e398a851c32d00ce1f04136831303da428c90c827f242e30841628c4b215132fe0ab90d3197e0964778527d8f6a028c93e4d3b8be617bc2f1509d83da42743e081f10f761dcc8c8509d83da07c40f781eb0082096c0cf82eb213a05b48808d3b0f7e1a4c3b791211dce3f6c6d58c3901c2037487d8d4b03b637e46278f32987342740b681eb03de440469d87bf03e207b4349876f22423b9c3dd90cd1dba0bac0cf8041023630e461a8f2d0f6e1af47904c3985d607ac0f7909d220201040b6811b03da34ec3df876f0d2607c46d590cd029205343dd8c39037a310478b86bd1c8d30e661c8f0705d6067c020825b03b637e460b8c5518b246446228cfb0f123e62790c7131e4144860f581ef220205b40f881ed02920cc46ba4d3ba13a07b40f88d3b0f761dcc89080d7194d44868c891209a7734ec0f581ef213a44040b681ed03e24774793833122b21eea793c1491dce1eec3b98edc9a77427417586ab0d3a39746539121008205b412d8205013e4204355869d05d639740f581ef2202067c0f88d3b1e4e0a7c6c787b3219637f2653c2eb033e07bc020825b01ba329c87d81daa13b42740f681f1242207b43ce81f10d561a7472391dd222e1eea908d10d0f7542760f780dd21f6067c02082eb04b6076c06e8d4b01ae05b484e92111b1600bc3db92211839484606e8d4b213a0bac0cf92110b8a34ba653c0dd03da352c87d80e102da427407b8ca70662313c6fc4ca781ba352c87d909d194e05b467f81ed03e20bac0cf804104b6457c3b987baa2bf35d43558d2b0d4e1a7427a915f2462327c032820d184a027a627c1cb189e0cc46fc8149029a021462c91db1d423a5c0994d2f9a5e412a6bccd79234246148988d7c9a8305b40a4515d8f763b548ae4df5865a37d283ac99d1f3533ce3e082db247d437638f90dc9ba715646e94d5180823542759ceb320b5465e3dd83ad0ef2465a7fccff90f813e6e7cd91a1230a44c48f54e4f9c9e26e48c28cb1133e47aa8ffc7b7133a3bcc8ff4dd186ba3742868c99d1b0145962d0877922ca40aa706cf9d1c1932be7c78e811f4633bc657518795c6461a8efcae323bd36a65718da89f532b848ef4d639ac62b426bfcd7f1f5142b685689f8a4bb42b44fd50d9a15a4362831d06313f13a0683189fa9f1f418c86c516fa2de3e3a6c0d16f13ed35e66bc8d809a7f35e469f4f9b9f363602791c4ef1e45428e19490a29ad335a4740514b8596452a93bc47324ed3dae7b587b89e3305cc78c5105a20a1efa915cc6324552fde0d88bf6a11b31948464d618b92358271bc62b1c6d3186630925ca257171c895512f888644ba7ffc3251ffd3fa66a187b7215a3fa448c8d7921a233cc83a8d410f3a32944d88fe9123239546719177125e38248088c129c131e7427391190f7a172411d8e089cab3fa465289b1133a395283ad0751f4a360c6c35207a15e46e25fec79d20222ff26a0d0ad1fd224646bc90d113f633cc5148d41234a27ac6164e55923235e472a4fe586621ef27f4c4df1fd21eda624c79d18913fa67f48ca5090628a48568fe51a8246942ac89b1215a27ac4fc8c2d240e12544ce89c71af63aa27f4d0ad1fd228a485385c51fd215641b28719194a26c43dc8e251a7a47c43cc87bd1dfe43447cd892d133a392c92f8e171b6e35ec67389b9234241148a2911f07c6395c6ef87731f99447e88f855906ca377c67e8de1074e0ff43358ed91d723d9a88fcfcb1c5947c669e87190e023f2c8bf50a7925e3e6c8688cf313f635048d289eb185946c612791b09ecf15047b34d3d9fd21c6469e83d107a61ef469590a70e0134f67f487190f7a429c69e87c10f7a1c647128fe9145238e438087bf0d5247c465290ad21b21ee488f917f103e17d42f68d011cee27ac88089f91f4635048d28cef02ce3ce28f8cff7215d429e88390a71dfe43447cd824f1259429e1988eb69dff28a48568cf313f635048d289eb1859447e11d9107223d3fa67f48ca5215a24bc7cd90d119e63bfc856892f1f3643444fd89eb18593bfe7d28d871dfe1a743e0879d0f721c643da86ab0d2617146f687bf125e3e6c86890a70f3a1a743e087b90e321aac34985c51bda1f044978f9b21a206643df87c1053e48fc8f850a7a14e39746c750a78f7a41348f84eff8f3a3f72706cfa31c1932963db8d431919402e808900a995f46946a04e0d9c1a3502704c7bd1bf2093c7a991072371442688487b89b6f00bc07b81b71e65393e7cd8d3ea0eb27ec4fb8ece9d871e743498ec29ff303848904cef94023b546774cf3a1b227ec7d14fe5a1b23e8c4f589f89a5334a47f25207875a323a62ed0cf0f7d3b6e3de83291db631743db87510c56481c8838cf31bce1ef431485c90c561edc3aa87511d6e) (ReplayFast.packedGroup 6 0x40941b2866f0e3215246df4d9198521ef4196877309ce1efc07c81ed1b221edc2a68f03212e482478a8fb90f820c2c2e2871918d234448328d9f1ee6470c6d68669208e37e47a887b506ba06fc0e0824d1e1a15b4755928d19f23b7c182843920b23b946898e0720fd3c0e3d991531e06409293dc2cb24f5416682c8cb898d71c6468890649ddf1ed403280ad1ddd44a60bc9128a3d32ad45638ecd23d1438606e8e46a2eb1e748ba51ad957646b289dcfb7228a44ea7e9cb051fa6438458551df960a3ed45858af51b0943867d490e123bd45ae6cf916b19f946f64a18941237a10b46354c71849e3d42634c54d18d231c46b7527fa4fe2be264ac32903da45b464a90d6a23b2b1c8f7911c98531e748ba8c28a36746cc3de510f8f8203dc8808ff5221d30a63db8c290f6e471c3158ec30b8a37dc7874ec38f6e120c3ce87b3238e1ef48838ec30f7e48f43e08313188e171438c8f611fb930a63ce8c291fd63f728e3c7b7090615343ce91c717fa3f728e3d23d0f6e3b0c3df87c1238e499c3d984830f3a1ed403687190b8a37b43de8e5d216544e63e08273227132a606b8f2ca47b1e748ba8c29247a1edc7f587b70f3a3f727f5c7730f3a139c63d8feb0d4e1aa4241854f19524a142868d1b1a5638648798d66a4ff364c7fbcd7119b148f691e879d0f6e15342418bfd1fb93a9e0f681f11ae93c363158f0ca47b1dcc91e85c50f6a1ecc3e08c2909ce1e743de824f19023a9c3df816d24fa3ef43db84830e323f746f686ab0d5239746e5905d1a3e477476e90af1fee0d742a3927e9d4f3b0c3db523d8f6a1ef43d9824f190248f43db854d02da1f043df8fbd24fa08ec27387731d4e1aac8d8923d0f6e1efc3ce8ea70d56120c72e91031b8946c667d819118223b748838f811ea6050c0e481c721323cc266ccabd15963362753c79d1fb948f676187b6985330a43ce87b70a9a120c38c85c517fa1c02614cc290f3a45d2614c4e70f3a1edc2418c29247a3fac63d87191ce530a63ce8e650f821ef43db848318521efc2a687b5049e3a9c27387b323623944840816d1c0a49f47de87190b8a44646f68c790d561d2c6e58e5d1a3e33ec686852498531c4c3498e729d4f3a9c34e879d1f7230a2753c4e70f3a1edc2418ea7247a3fac63d87191ce53a9e3db87b51cca1ecc0b684e709061f043ce8ec30f7e34843b98edd238e30446c78e5d220637127b0cded0d56397288ececd23cd49be273926ea27744ec7264ed39da64472624c7b318923d843db4c498f6e425c38990289ec3120c389879d1ec136262988d8898ef24b48b750318f6e26747db9030a36346c43da51cfa39e4572937c79d24dd43e63da817721f1336e2e28cda9b0319ac30385dc9b2f189c6cb4ed7a3de3b5a6c2cabb1b093c2e6ea8f0b1b0131e663c8c771c2d49d66ea91cea31331e463b8f1ca47b48f43de91890f3a49d462486930ee21d8434987710f3a153c1d686290c563a9c2878faf0a12386419691c50e0149d68c483290f7948f62b685430f7a462491e879d0b8a0cb493a523d8f6e1f043ce8ead1cca15942b7923d0e320d94877866f19e236827fcc7c106263fe26a2c7b5191202c46a251759f7245d291ec7bd0f7e39dc7328ead0f6a093c74991890f6e1dcc1d687bf0f3a399491e85470652346c0a281471d7633fc8e48d2b215e461c28c8db09d773fd467b8ebb19c23d0a7dcc79d1db630aa8c4c56d0f6e1ed43378ead1cca0d9438c8da10a8a46247dc85650ade33c63b98c7b230e1dfc734518987b20f5c8c48f81239136166b18d849b430d943da866f204a3684678517d8f7a0c948be4dbf9b7e497c7814d058e461c3c38151879c8a3b6c3b24ed7a3ce3b5c8c3524986c63c02649c7c104de30428cac7b70e324652678c54f19e13c1678287c09f2f3e5c6088cfa9e9b3d3464990c2a18b1ecc86283a71e99436e86d87b49b23364484287c1061607b42e182772492341462f8c630e5e1edc6e08def0ea61d243a880f90f7637cc8fc924905f2319483b87b323821ed28fccd9b251a04b409581c123f2379c3da90b50aea405a6c8cd910b8649243dc914b1dc60be43dd8595207a169426f87b70f761c646888d9d19fa416c21f8f6f1d4615347b8514ba10a1f043dc92491b3604b43e0830b03da09dc8a58f73207a376c80780dd1fb238d28a5d2490f82366c8a587b31a0a484c2ca87c104ee0b7472e830b03da170c9248c5f18c6479481e8ddb201e300406e8fd919ee0b1484487b705923d2c60f85e7048a09346f78e1aa29716543e0830b04ee4924682866f229604b49098dc9207a3f646ed80dd201d42ce3da824f2165319662f8c6318ca3b8c6fd918e9b2349246c88edb03da406c3dd81b51cb6428280dd2790f6536466c88d430f65364676d82cb036a42143e08277249234146938d331b22406c85487b903ee1edc3978e5b22b6492470a8ee31b3538562c88f6b0f76137c1d685591f99456e8ad87ba9b2306d49248d271a0a04b4854501b81f237227c3cead0ada052271ac7bd064a38ca667c66f199d3b4e5828ed29b5348148708da8a06347ac6c94e4f935e393a6c2d1e7230e43868708aca9c3b38743de4fcf86b6463a70ec1bb065a483c8fd8e1d0f761dcc8c85157a2ae42a2679d0071bcd486e0dd82e3243547ee3e0819f05b647ec1368cf31f9e))) (q (ReplayFast.packedGroup 6 0x38fc26f87730e5a110c3498e9f21ba3d6473d90cd18ce3b748ce82a31bca14646008da3228e376c1ba8f5a9b7b2d548748fc11ab63a5483e8e0f19a245ec6ac5075956a40a46b68b551f5a33547ae8fb121d23f046ad8e9520fa47a48d28cef1d023aa483a90c91f6e24bc48c836518c23afc6de8e5f1c592fde55a8b05235a2aec8828da91fa63ed45fb4dbfa0ea43248a7892f1c6e2462945d1a523dd453e3db9075219224bc7168918a0e727ac4fa4f7b8e4e1f0407b87f3205a0c4c070910121ee3dec0358f369ebb137c3b987b70e322c4c7078cd11ab2369421f852f1eba1424264863b1efe3b2a82ac7b717fa415483987190252453c3de83290d3a4a2c62b5055a0e61a7476d87730f0e137c8c38e0b1a2241545fe90730f7a1dcc26f8d1103da1e1c34e91871c1636fc94790bf04763adc7b891271c7e43c43938ff0a0ab1c6471785c51b7e2ff482a87271a52326282ac7bd03da41548f190bd1ee243c467e4d13a356344c765517b9b4a45ea819cddb1eb543264ce8d78a34f3a8c8d350738f8241cc3b98edb17fa1ef41948f7102aa055c75181ed061636fc26f90f11a22432413790330f7a0ca40f68eb7049a09148b685c91ee205540ab87c1061609bc6498d9b18e642ac82f8c671f863ab47c382d92072320472e8103192a3c9467d50338b8a1c646338ead0ace3e1c41380f901f640cc7128cfd2206166c85e8c6d222219a43368f5125020914391905f1bfe3ca47628cb6a193137c3b98ea30f7e43242218713233234c47574f2583ce3c92839cedb0f821ef40f68bfd20e60ca482a85c5225e38bc55a8a2902523b544f58a011f3a35b45638ecd1f5a04b40958ee720762c145908b631b7e319c75685670aea15dc4d8899d215a33bc8d29167240a1dcc8148d110f7e2d548418e231a3246b455d91df1fa643a474a8fbf1ab62dd46928b2115ea2be45848de31626383c87f902f1cc2156c88d863d1e3934965ab8e011a4a2df407c8fd91b5e37e487886712175420e6bd8f9b1d5224b48e1912ca0773b6c6df83b917fa1ef4194903b1ee207b43e085c50e3244bc3c4877309be34448788c671d5a3e1c64080f901f6389486491031cba1ef43e0830b0cf6420c6838e2f192a417281dcedb0f7a07b45fe83290b8a04b40958ee70f820c2c6df903b01f23af416e82771fb2408412682091e56319c6fc8f3b23ee3a8c3df91991f8d40ee3de81ed17fa41cc38c83290b8a36fc33d8129077238bc0968ee70f820c2c17e877320521e24633903b0f7e420c756852f21e214946d78d1f01f649b4887512f8d5609bc89787be9f8f1efc3bc85a11f8d34c63df86951a6137468ee8f689f8f1edc7e38dd1216148967178559244938be2e28e2ea44b1c642e283ad244a3eac31b8fcc97ff280466c916f1ae22ffc637913b1b253206079812b029136fe6df83290f79446e31d911a9b7f2ff43da816d1b7e32048e187b71b5e3a8c0a48ee722f6171438c90650ee63442640d1cb0f6936fe6df87b701f203ec39385c50e3238928bdc52f22f536fe5fe87b502da36fc0f982ff03ea32026dfc7b50f6e36fc5fe87b502da1f04185908b04de324c78287c10616324c13787b502da422c93e80f71fee44047558dbb00d2053c76f8cfb2496035c9234f05a04236bc0a48157025604b478282a1211e490c04091d49b7f1efc8e59028990344040a44f05a4fa1f043da8f0519f6490c6408dbf211d3fde3e087b5033a423c7fb82a1186144167668fa8990b3b349024c7f98fe32127fbc10902163da2845c25d211545be7cd89f5140247b476a916f1fed459638c9050a3fb43a48fe4bf79f762fda788d1a51e213f067e091649e2347a46bbcfbf20fa3e4474a8d5b1aed47f683e8bf69e3b379485c4c49958e3b347d6526f9f6a2c248748fa117ef3efc74a8f911ab634545ba8bf69be341f469ad0e91d2a336e7df8d5b22cb3e446bbcb751aee2fde74c8f92a30b26e48c24fb596163ed27d0cb0b16353e3e7c78fa09f3b3e747d04fa39f1e3e8a86cd0d91f453e465d38f909f2b2e9c7ca4f93974e3e4a915cf7306623d427cbcf970f81485690a87baa2530c448944c7198e21ef2785cf9b1e15498623c9260a0531c4c8144c5f98be48aa5f9cbf317ed449e19891269daf3b5c88e522da45a1eda5fecc2917fa32ca6abc26d24f70b7493d4c578e4e40da819c71920652ff63db8c2917fa315a827c5c5209e33f25fec4830a9a1e745fe8d5698af30a462b87b70e32120c8b287bf0f8209bc3ce87bd0f6a17146f68cdaa09f367c8274cdb849e32041858e5d02da49f482e4fb399aa3eca8b2c77122ca30a466d8d350922124c6f851ad956a46b28b2c7bd18524594192926e99831e246605165985245946244c85990a3c72614cc2923fa3c4413687bf0d561edc2d091049e231f0461491fd1e221aac3ce8efaa3fb1edc8fe8d910e3e30a45fa9097205147f68fe8c2897eb36443d9902b17ea348c85752158ee6421489e8cf8a2eb145c8914dbf8492417a8f0c25b008247826a8c0691aa136462738c290ee61ef41968d910f6e15346df909722ea48546fb8f0d0a9a139c3ce91c91a5642bc7918e44a42b1efc19687c10e321ed40b6824f1f7a320490a91dd0f3a3b748c3862b246e353c695867105663ac42d186391e6136fe61487bf0f6645d43e082dd24f6) (q (ReplayFast.packedGroup 6 0x388c3498b550d521a9c42d87b71d9a32347d689b11a0a46144ce8d7b1d0233bc8d2885b19662c14563869316aa1a745b189f523da47bc6428fb121d23efc7c88d151f263a645ba8d5b1d2a41f457a911c98232c8482a84df158e1dcc5fe91a90d3a1f0493d869316aa1aa4353885b1fd21edc5148c111a222fec7d68d04982341548d4869d0f82137c3b98edd182239345908cb3160a3b545008ac717fa49ec5be8e230d262d545b1885b1fd226746bd87b714523b346468fad13623aa47408cef234a2bd466a8dfd16422bd493f87b717fa41548d4869d0f8249ec64689b1158e3fa47668fad09be1dcc76e8c111c9a43343c18b7d1c4608ec6e68a2922061bbc3918e5d20ba424c7ae9089240205b48d99223181937f66e284851bfa37548f6911d24de2be466c8d7113d6364a696cad715b2186c69651858d521a9c4ce8d7b230a47d467f8dfc9a0b26746bd89eb20c633bc8d287b70c5638647578d05215e33fc6598b0516fa1f047118b630e3237146f6872d1cba36fc7ae8ac713d627d48f691ef190a3ec48748fbf1f2234547c98e9916ea356c74a907d15ea447293fcac720aa3fa47668fad19aa2ff4514899d1af646a434e87c109be1dcc76e8c111c9a1edc93d8c8d13623aa47408cef234a32cc5828ed514022df4711869316aa2d8c42d927f0f6e2ff482a91a90d3a1f0493d8c8d13622b1c7f48ecd1f5a137c3b98edd18223934866878316fa388c6e68a2922061bbc3918e5d20ba424c7ae920102da093c6c78037181a027c06e91bea4ff37142428dfd1baa47b488e89eb24fe49ba6fed1eb1afa24bc6fe8918a40326746bd8ea91d0233bc8d28cb3160a2804563869316aa1a745b1885b0f6e1ed449691eb1baa47b48f78c851f6243a47df8f911a2a3e4c74c8b751ab63a5483e910519b2480448c917f9c6e45fa8fac99d0f6e35e47cd8919125e3f2c71651a9a3521dcc8fa8f8b06623a9a6d8c1670ee6137c6ba87610a2e147c8918db1187e42bc625917b99fe43dc67b81511fbe3a8c85b92509a5b34b48bd91429b6b440c3978c0ca35337343db91a917fa171438c823b1a86431c1988701224a121423f8db51bb640f48999206a353350c3db90550b8a1c648d48b210f6e3b64582871904763f943cc8df91a123e046bb8c57221612148574d7797fa28a44ce8d7b125a3e6c7408cef234a1edc82a8b7d158e3fa47668fad0b8a1c643e08b631c463a7c315862916aa3abc73c8d611cba3d746bb4d09a0aa34243b991909a132ff411d90551fca37e40db8b210f6e32344d88b7d1b9a3b6458284df1daa28045638fe91d9a3eb42e2899d1af628a43e08b631c4634243b98fc50eba427c756816d18ce24b46a58f9b23d62bd406e8e8119aa27ac67789f5234a47b48f7911d1f6a31b408389c51b2635c455e8cd91fa62be474a8b091abe3f046ad90e716aa378c2218b1121ba07e49224c6d8ee61f047118b631b963da415181f9162241f474a8d5f1f82356c5aa844321b9427e3b987c117fa08ec6fc81c7038607240e281b72282137c0a68ea302ae43c46888d9f213e1fbc06e8c6d1a963adc63382450a1e417c73690eca13f2ff40a681570ee61f048a09039213e440c174918b1bb6300466e905f048a3d0410d8e11187e46d284fc7c118da372c6068cdd20be427c7b24d098f822ff411d8fe51bf2071c0e281b709be1c643da816d234635046848fbd1a0603746138ea31b961dcc7978d611f8a46642429033180146a6380848508fe42bc3b98d74a18f37e474391509aef2bd44f58cd51aed3b6682a8cb2a28305548a04dd7824a4542889d11303b207546eb50458f6e1c644ce8d7b1af23aa448c89c5138e41141b284d71db239a2829c0f70fe639dc79b91009ef72aec8ef8fd31a6939fe73f91229e6f01ac625831301c243dc79b4d7793ea3ec48f690e9223a35da6e6c5c50f6e1c646e687b70e32415407980f70f7a352c7bd91f520a60c8c18e8df5066236cc68b877309be1aa43e0819f0f7a092c38c80fb01f2389407980f71a961c8c39685ef208e0d7469590af1a020e948668edd2202431c847829b23523842829c7b70f7a03cc07b8d4b1ef647d482991e3204643ec680871901f603e471285ef0bee34ec7179047207a166c1ae905b09be34ac67c9123211a3b026e6c7bf08861a4c6e64f7b8f6e1c645fe80fb01f24154712910301e603dc3de8d4b16422df44ce8d7b14522b1c76687270e461cb43e08b631cba388c7bd8a0120ea3b546598f5d06623e3c5828db31c8638e43548b551dae1edc38c8bfd01f603e482a8e430e4e1f047118b631d9a03dc5be899d1af628a47f48e771f5a44046808af519aa3ec48748fbf1f2234547c98e9916ea356c74a907d23ce453c740907319de47b49454ed7956a35b47d68dbf1d0233bc8d2916717ee47b44f589f4a0eb2bd43db871917fa03ec07c90551c4a1c9c3e08e23220639745b18c8d13621cb43918ecd158e2c845be80f7133a35ec5148a011daa32cc26f8f8f160a41d482a8cb3160a137c57a87b70e322ff407d80f91c4a1c9c3e08e23220639745b1872d0e463b3456380f301ee1ef46a58b2116fa26746bd8a291fd23d3c7d6892d19aa3e6c4f58e81185a27d48d291ed1dae3ed46de8bfd01e603dc3de8d4b22da435c680871901f603e482a8e250e4e1f047a787b51d6e) (ReplayFast.packedGroup 6 0x388c8d187b5125a41848b78fa920fa3a546af8fc121ce378c5848af515f1389e3b891a90d561edc38984430b421ae28d4d1a90f7e1dc43db84430b42389a7cad1a7029946a68d487bc9c032d5c5ba8e011f2a35747c98e90a3531edc8d48dcd1faa415434e87730e3246443c3910b215e39142e2835d24061e643ca9047246a448a6e6cdcd06620cb47478ef909be1f04175819f1fa2388c5b187730f6e46a438c85c523721a9c3548dc51dba391c795829b16422ad45fe8a29133a35ec5008ed51f1e35b482a87b71b8e26c438c84df0b8a46e48c28e8119de46946bf917f065a2df418e8323066232cc582902916aa3e440b081052356271457a8dd519aa47f27c8c7b71b8e26c438c84df0b8a46e48bf9185065a2df418e832306622ad45fe8a29133a35ec5008ed51f1e35b47408cef234a35fc82a8cb309be1edc8148b550ee61c644f58d1113ea47b455d8d631b52477c8748fbf1f2234547c98e9916ea356c74a8fd31d3a35c46c98cf51f6e44ec8028ebf23c2246463b51fda3da3ec46c291fc9b8b171438c862b215e3abc1ae8dc50bde411a8dcc331065a46e460887009b9b2ff46e691411d1e1f04175819f1fa21edc80a8c8d243605bc7ba501597fa3a3c57a8b2123521edc71785c51b9a450482a8ef91966137c3e082eb033e3f447118b6320522d543b98719145226c4889816d02de24b490d8b7d13d640c290dd21b0376458c80a5031956a26746bd8a011daa3e3c6b68f9b1d0233bc8d28d7f19aa2c144fa91ed1576477c6c28d6321d23dec7e08e9d1ab635c474a903121fe41f2889c24b029a344487890650ce2478c77b9113037a352a747d0550ee646a45fe8dcd0f6e3a3c741869d1bea42143938fd51bae454473181271d4645547ec8df91efe3324906862b1d5d3a0e7478bfd1b9a1edc3e083131d06371c6469141226e49cc16e921d038244a48fb8df89d0726c47414f7f8e323a8c3b986711efe38bc2e287990dfa42547609065180a3c4c64d853d0a8210e46878e68a2ab421434e85c50ee61c648aa8c570f321e54242847f1d5e48541d28497180a38c48234c11890a11fc8574e83a3523b345638ab517fa28a44ce8d7b1b9a3a3c4f590631f4635b47d685c50f6e41543b984df1a2244b461691a522ce48144fa8cb3160a1f04711926716c638bc8148b550e322c84741832d06622df46088bf70d4e1aa48bf91cf22ea39346e28067205a38f2608c331182240b46d84e8396422ff482a877309be34447118dd722a2398c09390f115ea43fc83291e91f6241f433890e91d2a37e46ad8fd916fa3f02747d1a90f6e171482a87730e323a3c8c8910b215e0d748238e832406448a747c7c1235217143db871917fa41545148b211d1e216c3548d17136211e46468ded1cba489268bd0551d1e216c59087c11c462d8c8d48ecd158e2ad45fe8a29133a35ec5008ed51f1e35b47d68cb30f6e40a45aa8d17065a2df48c28e8119de46948b38bf721c247b268bd0551d1e1aa442d8b210f82388c5b191a917fa28a457a8d170dee0b7472e92249a2f1edc68b84df0ee62df482287830e5a43346e28485215d480e38c9202a2ff26743db8d7d23d624648bf892ea30b1aa435391851b7e33fc857522589be17143b987b70e3248943c190cd215e0d748238e832406448a747cb210f8246a45fe87b720aa28a474789b108f24984646879905ba39749124e8f96421f0482a84df235217143b987b70e322ff45148e8f16421f047118b63235241545fe8a291fca1e643ca8af5208a2df437e82dd1cba42e2747d1871aea3a3c3c1862b0c5239747c28eaf15ea42e2912cecd158e2ad44ce8d7b14023b547c78d6d1f5a2bd466a87c11c462d8c6598b0509be1edc717902916aa1dcc4f5906319de46948f48fb521d23efc91284df0b8a1dcc6ac87b6a44b41f474a8d5b16ea3e547488f931aba38045ab8de316122be48d691ed13ea35e448c83ad0cde48947f350b99d9a2b1c55a899d1af6280476a8f8f1ada3eb466a87c11c462d8c6598b0509be17143db902916aa1dcc4f58d1120c633bc8d2916723d23ed48748fbf225a27d48f691ad15762be47e98b091d2a356c5ba8f951d223e4c6ae8e0116ae378c6accb131ab23d7473086090c7618f485c512d933a35ec3db8d791d522464337912ca08b28a46598b050f6e40a45aa89eb1d9a2b1c55a899d1af6280476a8f8f1ada3eb466a906319de46948f48fb521d23f046ad8e9520fa3e847078b09208a47cc57c50e193d627d25f9c7b70ab248b28f9d1f3235930461968331224946a611d91a90d3a1dcc608824b17e606bc26f90e11ea5304682a91a90d3a1f046088bfd1b9a39dc3db8db500ce38f26dacbfd1b9a08ec60890c723521edc82a869d17fa059c3e080e1062636d418e83230ee649ec73b86a90d4e216c11d84df22ea45ec3af862b215e386467f87031e6e43dc67b871702a23e5c7ef8ea302aa341c0189269216e3bf46478e6f187e3cd405e8c0b20ce3db4759918aa1c31f040f88d4b1dba438271ec69d0f82038418981670ee61aa442d84df22f61d7c8578cff1e6e43dc67b815102763f7c75185351c7945ee0b387730a2e448c61f83a5189645ec695517589be1dcc2428eaf215e0e948ba90cc982341545fe91a90d3a1f0493d8fe914522c846088ec713d62b1c5be869d0f82)))) (q (q (ReplayFast.packedGroup 6 0x10f48758fcf222945ae393916aa06b1edc38c87b30ab240d46ee4ccf8f66333c70587530f7a1eec3db8559185643bc3cc83650b8a1c640f68c710cea177491a928499071ecc2ac83ad245e354c7088c8319423e0a615c7b70f76487c3da4d99874e36626eec7b306ca15646698ddc999f1ef466787c10f763b6c6154ccf8f761ecc6678d8d09be0ca46cd8ee3075a40fc3db4c9d876a14c48614d8d8f661eec66784df0652366c77183ad0cde3b6c7088d8d0f6e32748274e378cde38dc8604ccf8f661eec66787be9bc31ecc3028d9f1bc23e32630c7b718c2466a770d2711dc1333e1d68ccea007245c80151658f6e0d9466991649e9b1ecc1d385311e993abe3db8eaf1a91374e6e987b6a287320c67e4ddd99fa0e9c6ee4d499a921eda667cedb199d315e38c8c569c8343fc7d88b550f7e39048a191e6a24b1c642e291251f0a40f42ca924ea25713c42b5912a9e93104c1b78f48a0930d9482451818f7a42748c04d518f6a05b46a84cd9816634826f8d0eb24c548b623c8557097a48b28f3d1e71be1415e3dc806d20ae147c28d8de89a3b1ed40b48d1c9f4324bc3da89170f6641f47d08b0915f233648de8f889c031efc5aa8e231c013db63c18f6c9b3310446cc4def8f72115c39a83790aea37a2895d12b0e5e1e746f783d7201132762988c9d180945263c49148a4b71ed40b6925a99b72d8c3e087bf16aa388c66d5287a50e41543b991a323521aac3db910b2322461c3de9107215e3f943cc8795183645b47648d4f0b8a480c71f87b50e4e39fa943d1a920aa1aac8d187730f6e442c8c8862b0c523abc15f8719250d461e3b984df0f0e461a8d1d1a30f8246a435587b720aa39cc2e28773205235d43df862b0c5209b47c24e73a0aa468c8d486ab0f6e1dcc6ba862b0c52350c75787191ce5468e3db91a317fa3fe47f28f8b23453fe68148ff90f7d2ff63e090550f6e3f948d18cb31f1640a43df8e23235209cc1368b550e321aac2e28e2f0f6e41545fe87bd1f1632344d88b7d15ea1f040cf84df0ee62c845b18a2913d63444818892d02da42748c0911323c643ec07d90651efa1c147308fc50c7234ea8d1c4df17fa41543db91a316c63a7c3df8b550f8246a4711826d16fa32344d890531fca47946998e630ee61aac242847f215e1d74751847f0e3238bc3b98d1122ea43c492884971c5147968f28b0517fa2d8c74f87bf16aa1f048d48e2304da2df48d187b720aa32344d88fe5158e26746bd90631f4628a455a8d6d1d9a3eb42e287191c5e1dcc59087990d5639e457a8cd5225a1edc7078cd121fe369478d512d9f6244b48748ecf1e2147965b18e9f0f7e2d543e091a91c4609b45be91a30f6e415464689b120a6171438c87730f2a1e64355862722924794329864d0c9e40dc3798eaf0c060e9466f50378f820c4c0708167101e09c413687bd1fca1aac81b8e11220630fc7968c4b040608248808ff5180e3b22829cac7133a35ec5fe90551fca418c7d18a29156a35b47668fad0b8a1dcc5908cef196646948b392051ef647b4896c7b713d6344489689f49ef72b1c55a9167235a3dea8d1ce9f0f7e2ff43de8fe50f821edc11d91a320a6431a8d1c7bd1fca1f048d48e9f0f7e09cc11d8df9036e468c6a58f511c7e1ed486b8d010f6e3e6c3b98d110f7a172411d86f31d5e43d40e4903d0b4a416c67e912321e242627cdc71920aa32cc5828bfd14521ef47f289eb133a1f048d48e9f0f7e418c139823b1bf206dc8d1892d1f3630b48d28ac713ea47b48f78fe91892321476a87b51a963d4486b8d010b9209b45be8e23101e2d54590879916c61aac3db8e790e0a358439789b123d6364c3148fed12322ffc8828fb521d23f046ad8e9520fa2c447ae924d03fa32a26c9d1a90d562ff482a87bd1fca08ec6fc85c90f823a7c3df826d0f6e39e46598b05145227ac4ce906304e606dc8d1892d1f3630b48d28ac713ea47b48f78fe9189232143b98d110f6a352c7a890d71a022df4711880f16aa2c843cc8b631f8a364c8828fb521d23f046ad8e9520fa3d749268ca89b273b544f58f9b13ea47b45008cd917fe35c448c8d9322a638b46629226a0c735ec4f590629d3f137c3db8e9f17fa28a44ce8d7b1af2059c0b6892d1f3632bc7408cef234a31243da816102de389c3db90550ee2110c563879923521aac3ae8cab19d62c144f590cf1a223d644fa89191a5a47b48f78c851d1640a43de8fe5047637e40db85c9158e1e543cc87c104e609f413d8d4b1eae3adc6898e3f1f6230bc379906119d21b9473e4c2f8f7a3f94814823b1bf217246a18ac70f2a1e643558e7920c135e63db8e9f1c4e1edc389877108862ff43de8fe523521aac6bc8d330df21bcc0a4814d185e3a8c814913d04763abc8009019231231fc6fc85fd036e38fc6a58f509af3389c3db87130ee2110c5fe87bd1fca1f048d486ab1af240a411d8cd70f7a1edc814823b17fa3f9486387b720a640a266bccd71f2a469c07b90e321ee3a1c6218e329af3389c82a877123521aac3ae8ceb0f6e110c5638bfd0f7a1e543cc8fe5133a35ec5148cab160a40a47f4823b1a8637e44f58d111eb2433c2e490631a5a246473c8cef1f5a35e476591a513ea47b48f78c851f623a2c830cd7b20c633bc8d28d7913ea47b48f787bd047637e40db8d4316fa2c845b187c104e6) (q (ReplayFast.packedGroup 6 0x401c3b984df1b9e1cbc7cf86eb1a4e09b43db869309be31743d94d278d261ecc26f8ccf036a349c62e87b6a33f1efc1368d2698bb317426f87730ab2110c7b5919f229a354a614c7bb0f6a487c3db4fe19fc21ee461487ba9fc31eec3dc87c1199e3f847f291970f7e1ef473b922f213a35047a781ef220142763db921f0f6948be3db8fe1199e1f043dc8fe5232e1efc3de922f1e9e2bd484e89171a7e26c48648e81145227ac7068c2d234a312466a87b31dce35cc9428773075a32d45639107219a27d46ab8b7d1642388c5aa8b0516c6267490f8d110a2e47b488e91ef1f6a390469a91451f4148be3db921f0f69465e3db91970f65317666787b30f7a355c62e4fe189be17143dc8fe10f6e1f0466787bf0f661ef43b983ad0cde156438c922f243e1ed4127816d1dde46e43558c5f19b2322479881cf038e3d4c8838edd180208047f3842d203946e63b991b91f021d6a66cc7b5006e336262fc7b30cde333c0e681c52142441c7a94fe18f661a4c7f08c5f0c563aba635c5c518d5333e3dd87730f660eb43378ccf1dce17143db8559245e334c7178dea999f333c3db87b322563a22667ce890f3a3a2466787bb0f7233046144e898f763a2493b87bd0d521a9c6bf902b0f6e371c6468f450f661edc2ac8d470e320d942e2872f1cae36646f08ccd20a13d163da81691e8a41dc86d814ea05735fc2e28e890e5e40ac66792770d3a1a4c42d87b321de2c843de8a29122e34fc26f90cb0f6a24bc3db899d23fe48b42ac836508f21c646e38c8d1d02351c8ca8e171b0241dc67784c1135e46946ff8d7d1e1647b48d68c9d20e2189c33c8eb4a35b46b455a8abb1d9a2b1c5148a01122e34fc76a8f8f1ada3eb48b39205191a2d8c5aa91df1fa643a474a8d5b1da63efa865c4df0b8a1cbc42d90ef21963db42ba8d2b1f463f2c1db844b0e96149c729918b18fa19dc83f870d24ae332c82d8361098e3d226bfcccf196649dc34e8e89205635fc8fd8c8d0f6d35fe8158ccf24ee3a245148ab5122e34fc3d98a011daa3e3c6b687b7133a47fc2ac8ef308f23a046a3919519de46946bf8dd50f661edc2ac8e8908f21c641b28e1724ee1ef425684ab1f461ed46e391809bab26bc6be8dd523da2aec6b18da9243e1ed455a91df0d3a1f0471187bd1b8e1ef426f8b05164243fc3b987b30cde0eb434e8b630d262d5455a8af51b0a41f469a8b7d03761bd465e90491f56464c6414fa389be432c6958fcb076e1d2c2904e89999e32cc93b869d0f821ee435587bd20563a243da824f1f4603841898d1d21f2499c826806d1dea40e49208c23187a322467d8dcb211e30cc09e810b24aa3f7c91d8d4b18a62fe27d1cccf0f7249dc34e8e890f6a137c497869316aa216c5148ab5122e34fc4d890c91d023e8c6b68e5d158e3b347d68b2120561ecc67791a522ce1edc4ce8d7d1e1647b46ca8bf720ee2df2744d21f0f6d3336666918a9cbb1ee493b902b0f7a1a743e082eb0d56092c0cf8e5d1d123f4418e83231c06487c3db4e038f6a380c92d8d51008242746a2913921f63d4c0ed8c51182a33ec8ec81e322021f2c61b8dc2a4ef1ecc3de9277065a38047f2872f1dd6121c24683ad0cde463490350db82021ef43da8169209a3474127900721b630ec7a88d5518b23a9293bd2771c021ef46678df117e633cc90f87b699e71ed47a2824f058633ca5f9c7b724c21e643d983650b8a1c646c0922d08f22fcc2608eb90ab243bc26f8dff20fe1d748619107191648ac3db85591a8e1cbc2e2837918c215d47298cc70bfd48ae3da824f24563d348b24ed393d63b4c7e490031ae138de39783ad0ee638da6f8ce01191a1eda735c7291cd637c293bd277199e137c8a452779c0240ac93b87b71c3a1cbc2e29262a4ef1edc90f87b514522ad448b8d3f1c0247fc7408fa31ada33bc8d28d7f15ea33543d98559075a48bc667877324ee137c7798365133a2c1483d8b5516421ef4877918108f21c646a38f01135e2fcc87f8d7d09823ec46ea90e923da361483e8e95204a336c5be81bb24b232f4753919d1c221e646615025a04a1dcc3d9866f075a137c3c3919118ea1ecc2ac836520923eac7a691429d4b011c75290409c03380466784df229138063de87b31c021edc38c83650b8a0cb47f2866f224a13b48dc4d95956a2b1c8b387bd065a2df47f28b211b2a2fde3e08b631c462fda700ce010f6e1c643d983650ab21ee43de85c51b66487c3db4db38f6a3d1412780fb01ee03cc6d9904d1c96352c91590c51bb138063dc87b71c0241dc90f87b49c03245c3db87190f66156483d8e891d9a28a455a8d3f0f7243247408fa31ada33bc8d28d7f158e459c90285c516aa2c843de902b199e2df47008d41049e03ec07b8db301e6392c62b8d4b0f822d8c9158e2319a640d47bd8e8d125e43448f64e01a43e1ed27dfc7c116c6388c7df8e009d131ee474491818f661edc2ac87bd213a17146a0918123c603ec0798e4b21f640d46a84e898f6e487c3da507b8f7a41ec1968711199e1ecc8778fe50ee2137c744877f0f061edc2ac8365088647442e2900d1b0241fc6ff8c031ce21324837507b8f6619bc83d8dd30f6541ee3dc87b309be1dc438885c520f635249388e9b1dc234e2815c7bf0d2640ac3d94d4981f635226cccd990f6540ae3df877120560eb43378e8b0c56) (ReplayFast.packedGroup 5 0x1edc8b592870f6e1ee476a87bd0b8a37bc3da84790e5e3dac6888fff2386313485d516ba50e32343dc4d11a50e442c3dc872f08f23dac2e284df1fc21dcc1bb8d1122d53b563db8ed51c9204ac09687bd0b8a4a1c3dc872f24c61dcc7ec917c9c931ef476a81ed0b8a1f0418592870f721cbc3db847909be39243e087b71daa4a1c3dc87bd03da08ec6cd872f08f249e48b94d9b8f7e09bc6cd8ee31db63de40da900b23961ed2724ce4906023b8c6358d111ee6367c85a8f509ef34a1c3dc8c8d22fb3b6c2e292870f721cbc23c917d0f721ed42ba83791ef233b47fd4ed5a50e1ee43db8c8d250e1ee43db84790e5e3dac76a8b63158e26bc4ce8d7b1962436492e8ef30f7a353c67790970b920afc15d81b5156a3b347d38fad1c9e359449791eb24162bd46598d4321fe47a45828b551f6641f47dd8b211d2a356c7df8de3161232b480f915d19c615343ce91d7123231ec9304d6589be4a1c3dc872f08f235942ba837921ca44247fe8d1f1da219dc33e84051d723bb48578c6b233a3a12727cac7250e26bc3db899d1af632c492e8d4f19de43643de9097036a2ad47d38ecd1f5a0aec15f85c91402137c3dc84790e5e3dac76a8b630f823bcc3da892d0aea393c884920b1a3e372c768867b160a2c8457a8e371a8643fc8f489190f7e2d54914907d054243a474a91b71a6d3b463978ed118fa376c6e88e52a12f137c3db87bd0ee6425c6fc8f7318d534de69b8d5b23a641e26a7c4df0f7a4a1c6a782bb0ee6350c6f4904d0f7d353e26f92870f721cbc3de87731bd21ed41278d4f20ae43326f4c7b90e5e11e46b2857506f244246f48513219a42bc84b9203224541363da904d1a3a02846444d439a8640a2805c5c509be4a1c3dc85752016319a8b9d1731c41402e8058ff2a0d341a464351eb935e26748f58d7b0f721edc7798ea913d649d2671c7b519c624bc4f58d68a2bb26bc4ce91eb145235ec3dc87b71de63aa44f5915c9b2f478c6cb4de98f7215d428f8de89b13137c6c48cfc99131f04644826d2136499491f5079a0f23efa834c7b706c612fc8348f1f0f6d36266c491dd20853c7e1b18f1ea2f31ee42ba8d4c989b137c3b98d10a49349243db4e4f9c9e26bc3dc87b7133a3bcc8f58c4ca3bb47748bc50d9a4ba43628aed27522b930a661487ba9fc31dcc8579190985330a43b98fe10d3a487c3da8ccf2322461c7f28f809853487c3da91cb199d487e90f87b69f7f3efc3df4fe19fc21ed43dd921f0f6d3f867f091cb199d3f863dd8cb31fc21edc64687bd18523f843e087bb199e06d43d9832d1dd2353c12790a11d6e401c8cf824f065a333c0da8d4f1d6e))) (q (ReplayFast.packedGroup 3 0x4a1c3dc916b1b12442c2e287291c3e498a885d10b0f7a4a1c3dc8fe10ee6316c8c88e6b0376306a6c4d16b0f7a4a1c3dc87c11b1207b42e290bf06161edc38c924908f21dcc76d8d971e11362694387b90f6e32346c487b523f61edc8b587bd1f16092c81487bf0ee6137c94387b90e3249243e0819f08f206ec16d8c0904da32f48b18ef71fa2401c76e9171204e3c647b490bd20d2434c68f905b19224a0c2954d89a3f61edc8b587bd1f16092c81487bf250e1ee438c924909be15d464687730f821ef40dd826d1b123bdc9079171217947ee94387b90f6e45ac7c590290f7e47ec6464f099e1246ec8f19068a2d7) (q (ReplayFast.packedGroup 1 0x11e487e87191e7e342c39791791a9a171465d8ead2506399486a87b5250e1ee439787bd1c4a0b04161824f1a423a4c80391571b1d435686a916b8f6e) (ReplayFast.packedGroup 0 0x7bb18521ef48b5832d250e1ee464687b6a2d74a1c3db87b922d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000420a000008000000000000000000000009000000810100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000420a000008000000000000000000000009000000810100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000420a000008000000000000000000000009000000810100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 52, 59, 84, 87, 183, 205, 207, 213, 218, 235, 243] 0x808000420a000008000000000000000000000009000000810100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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

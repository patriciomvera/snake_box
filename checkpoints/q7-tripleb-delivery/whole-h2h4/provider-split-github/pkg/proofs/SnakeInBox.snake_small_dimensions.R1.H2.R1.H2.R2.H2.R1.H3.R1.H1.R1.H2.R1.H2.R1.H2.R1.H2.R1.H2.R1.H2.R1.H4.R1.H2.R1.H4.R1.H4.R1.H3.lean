import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b124a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf5de4258)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11d88a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x128649276)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe75c7250)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c6a8d3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x118e2a26c)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1025fd3f8)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12781e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17a2ec568ab)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11361f26a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfcdf225c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13065927a)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13a2544681d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb5d64234)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1398c2)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x20230440841)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x108e0a264)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd55a3246)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x141852)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b724c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x14227c4e89b)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110619430)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f89d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12e82c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x12c651278)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb1d5c2b6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x138840)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105603262)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd1d9c244)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe45c124e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da394668c5)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x115623444)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xff5f73ec)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc9d8c240)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x133e604be)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x14227c4d897) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb9d6c236)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x124e42274)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10ae0e41a)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14167b284)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a62cc49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b324a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba3544e895)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x134838)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf7de825a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x12a64d276)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x129822)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x11ae2e26e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x122814)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x137e684ce)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe35bf24e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x114621440)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xfe5f525e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc7d8830e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x13224444809) (leaf 0x132e5e27c)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc758db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb7d68236)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x109e0c416)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x124818)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ee76282)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2744a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b924c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2dc578a7)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11161b434)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x13d84a)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a8a4)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11ee36270)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x123816)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x13b66f280)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe5dc4250)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee39c6b8c7)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11762726c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x130830)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x19623445883) (leaf 0x134e624c2)) (leaf 0x1de3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10415f) (leaf 0xf3de0258)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12589a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14267d4f8)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb224a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10e615266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbfd782ee)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12964b276)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1378be)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe3fa)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1376674cc)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe2dbe24e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac578ab)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x113e2043e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12f82e)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13165b27a)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeedd63aa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb6d66234)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10960b414)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd5da4346)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13de74282)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394568a5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfadee25c)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x104a07) (leaf 0x12d653278)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeb5cf252)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11de34270)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722a452889) (leaf 0x154878))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd259d338)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13a66d4d8)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x128820)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c678c7)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1368bc)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xffdf83ee)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1346614c0)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2844f88f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12c828)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x125643484)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x14224446889) (leaf 0x141e7c4f6)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12681c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2dc4f897)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10fe18268)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x73066)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf8dea25a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e80c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x13c8c8)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb0d5a2b2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11be3026e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd0d9a244)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe3dc024e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x114e22442)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfedf63ea)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x120810)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13365f4bc)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf0dda256)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13a844)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x142854)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b8a7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c436)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f80e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x12f65727a)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb4d62234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11fe38270)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132834)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd45a1246)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13be70280)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe65c5388)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac668cb)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x117e2826c)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x101dfc260)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0x121892)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x13666527e)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13b846)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdbdb024a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x142e7e4fa)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 3 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3ac678af)) (.fork (leaf 0x12e25449883) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b1360)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10de14426)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbf57723a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x128e4a276)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xe75c738c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8d3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x13783e)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x102dfe260)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x13766727e)) (leaf 0x1f63ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe25bd24e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac568ab)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x113e2026a)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfcdf23e2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee5d53a8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6565234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12163b272)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10960b264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xd5da4246)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdf5b736c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a268)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12e8ac)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x102a03) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeadce252)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb255d2b8)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1388c0)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c336)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d280)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c1380)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13683c)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf825e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13466127c)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf25dd256)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba56d236)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x125643274)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x141e7c284)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16a2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdd5b3364)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3545a895)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1348b8)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x72064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf85e925a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc157b2f4)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13c848)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1298a2)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc758e3)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11b62f26e)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e00260)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x122894)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe35bf37c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x114e2226a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfedf625e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xc8589310)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13365f27c)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf05d9256)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8569236)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12363f272)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62b4558a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x124898)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x13f677282)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c578a7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x111e1c268)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4d82302)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xecdd2254)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xb4561234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11f637270)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x123896)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13b66f4dc)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe65c5250)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c668cb)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11762744c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x151872))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1308b0)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x121812)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13f84e)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x85)) (.fork (leaf 0x13e26c4b81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x126e46274)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdb5af24a)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x16228448889) (leaf 0x142e7e284)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb2362)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x17a2d44e895)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10e615428)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc05792f0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x129e4c276)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c728e3)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11a62d26e)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff260)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xcf597242)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x137e6827e)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe2dbe37a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x15222414809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12f8ae)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xc758730c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13e84c)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b826)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11b806)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x12263d272)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x109e0c264)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0xd65a5348)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x13e675282)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdfdb836e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3945a8a5)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11161b268)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc3d802fe)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12de54278)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12a824)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb355f2bc)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xd2d9e33a)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x13ae6e280)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1288a0)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c678c7)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x116e2626c)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1005f93f0)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xcb58f240)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x134e6227c)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12c8a8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x125e44274)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12581a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14267d284)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdedb624c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4f897)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110619268)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf95eb25a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11e88c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x12be50278)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe9dcc252)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb155b2b4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11c63126e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd159b244)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x140850)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe3dc037e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba354668c5)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11562326a)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f725e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x120890)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x133e6027c)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf15db256)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13a8c4)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x20238440861)) (.fork (leaf 0x1d62b45588b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1428d4)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1358ba)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xfc5f13e0)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xeddd4254)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb5563234)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x139842)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1328b4)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd4da2246)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13be704de)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe6dc6250)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac678cb)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11862926c)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1025fd260)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x87)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf55e3258)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x11d80a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10d613424)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdbdb035e)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x143856)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f47594eb98b2e167c44c4eb78cfa24dc3404eb58eca1d9c6fc4eb38d1a1a1c6fe4eb18442211c3744eab8df23aaa757c223044a37da756ce9b0da63aae37e8dfc9d53221c1b48ea780e20512752c8830a4a246c28f4ea38d421a946fc4ea1910e053446681489d3f01c442588869d3b09d437c86f29d3722243678de70da53a6674a8e97843e086c6fb4e9583aa395a749c201040e37ea748ccf51a0939367268b6a9d1f39345b44e8d9c9a2d9a745ce4d16c93a267268b629c5b38b45404e879c5a29fa742ce2d14f93a0e7168a7a9d0338b453c4e1d9c3a29ca73fce1d14e139f670e8a6e9cf738745364e799c3a29aa70dce1b14a939de70d8a529ceb386c5284e739c36293a738ce1b149939be71f8a449cdb38a44f94e6b9c5227c2734ce2913dd399e71489ec9ccb38d44e84e2f9c5e2702731ce2f137d38c671889b29c4b38c44d84e39934638e471289949cc338e44c84e5f90f201aa72ec87d00a1396e44688471cb317f43c44e5784b2091a72ac4bb0a45394e29384ad0a05394624b84991131393e2f0879b0c2935066a08df69c9b2d7c7028b609c97295c25a8a589c9304344414e478ed21dac6fc4e459102140c47e85009c8727244e58e218832221270dca491c06292a70eca6714d238ae71584c5098e221c069888c9c57220c06780d1110e13244464e2794ae231c52c4e2395062a1470fc0eb01ee220427488829c5b29d47058a769c7b28dc51a88c1141939060508a209c7f38fc5188a211c6638fc71b8e29146239044f189f3140a38fc7148e35146239045198a191436283450089f11c7a2782719c9f7117a27e2720ca2113b222cc4ed4e3f9c7e390471489f51c6e279c71989d71c5e271c7168e1f1c46389c7158e1d1c36340c68089569c37386c4b24e1d9c3a25ca715ce2b12f9389e713898a9c47388c4cd4e1f9c3e26aa716ce2d137139067148e371c6a38bc7188a09141627e44f989e313ca276c4e989c1136639047128e21132626544c789831b062602720c9a308f2267a71fce291c6e38d450e8a1f141a38ec50289f313ca38f64e889c91162272a71dca0d13ee22dc4fc4e399c7225fc6ff89809c7338844c14e2993d238244f54e379c6a38cc4ea4e359c6a38dc7148e251c4226944d3899f132626544c789831b02260271bce31136938d671789c29c6738cc7188e2d136d38ce71789c49c6326b470389ae9c5f26ec70089bc9c5b387c71489a89c3f388c70f89989c47389c71189889c4f38ac713897a9c5738ac7168d0119fe2552716ce1b12c538ae70e89709c53387c71289969c3f388c70f89869c47389c71189789c4f389c7148cff19fa254a714ce1b12c1389e70e896e9c4b387c71089849c3f388c70f89769c47388c7128cfd19f62542712ce1b12bd388e70e896c9c43387c4ba8e211c4633e467b894c9c47386c4ad4e219c3a25a270fce1f1c4233ec67c894e9c43386c4ae4e1f92d6387643e89669c3721e44ac4e19801223ec0054e17801223e40054e15801223dc0054e13801223d40054e11801223bc0054e0f801223840054e0d800a22a40034e0b800a229c0034e09800a22940034e07800a228c0034e05800222840014e038002227c0014e01800222740014dff8002226c0014dfd90fe21ec44a4dfb90fa21e44494df990f621fc4484df790f221f44474df590ea002a6f9c859001537c6407800a9bdf184c0034ded8c22001a6f5c60f000d37a630680069bcf182c0034de58c12001a6f1c607000d378630280069bbf180c0034ddd8c02001a6edc5cf000537662e680029baf172c0014dd58b92000a6e9c5c7000537462e1800a9b9f13740034dcd89b6001a6e5c4d9000d372626b80069b8f13540034dc589a6001a6e1c4d1000d370626780069b7f13340034dbd8996001a6ddc4a5000536e625180029b6f10dc0034db5886a001a6d9c433000d36c621880069b5f10bc0034dad885a001a6d5c42b000d36a621480069b4f109c0034da58812000a6d1c4070005368620280029b3f100c0014d9d87fe001a6cdc3fd000d36661fd80069b2f0fe40034d9587ee001a6c9c3f5000d36461f980069b1f0fc40034d8d87de001a6c5c3ed000d36261de80029b0f0eec0014d858772000a6c1c3b7000536061da80029aff001c1d980049afb001c1d880049af7001c1d780049af3001c1d680049aef001c1d580049aeb001c1d480049ae7000c1d380009ae3000c1d280009adf000c1d180009adb000c1d080009ad7000c1cf80009ad3000c1ce80009acf0e640044d6586e600226b1c371001135861b780089abf0d0c0044d5d84f600226adc1c7000935660e280049aaf070c0024d55838200126a9c1bf000935460d080009a9f067c0004d4d833a00026a5c19b001135260cc80089a8f065c0044d4581ae00126a1c0d50009350605880009a7f01ec0024d3d80f2001269dc077000934e603a80049a6f01cc0024d3580c20002699c05f000134c602e80009a5f016c0004d2d80b20002695c057000934a602a80049a4f00b40004d2580560002691c0290001348601380009a3f00940004d1d8046000268dc02100013466002801f000d345e002801d000d3456002801b000d344e0028019000d344600080170005343e00080150005343600080130005342e000801100053426000800f0005341e000800d0005) (q (ReplayFast.packedGroup 6 0x226268fc5450a962262775c6bf1dd534763108df89dbf3b7c01988811dd2347468f8031006622046ff8d1b1a4200dc69580351dbe3cbc7918f0710da22043f388831e3e3cb430d8191111a3df40c68f0b1e1a19847b5866d0fa636847234f6b8c3622043f38661110e108c7b54f5988821c52785c8870e621c7412686bb0e82108c7854f2387163b7a79dccc5198e3cec41688889e5f00cc76f8f2f1dd222026ecc70d0e0e37f27c2c6230ed21f2a792c8c902253cbe76f80331a56347c68d8dff0e8e22047978f249e5b1fe47964f2f910606147974edd8ec61d846fc4f458c46197a76fcedf1e893c2655f8ad29dbf00c401b8d1d1dbe348401a8f09006622047838f0d1c0e37fc3f38edd11123dd47c284e71ea93d1601988810fce34ac0198d1f1a3a346c01880371bfe348401a8edf1e8a37644438f2308463d62791c037006a347469080311dbe3c2469580331a3e346c6ff8f451bb2221c4408f0d1e46169c2b281629eb3221c44188811eb23cc46e38f891e2606447c54f598b2a169c0b2818d0b7a3d627c4c887111a12f47a785631f1137664408f071efa3d3c7988f091e1a3cd46ec8f371b3e3d4c6fc4f379efa22347b487411e6d3d1668e8d1b1dbe348401880350066220469580371c0e347c7a288871e9216542d3856502c53d6622d84511eb23d7e482848a9e933c247868f491ed2108c42587410ddd3d167848f071efa3c344468f49108e3da47a2890f1b4e3d7c3794f458e823d127c9c8470d6e17e47c8c6f3121e1bb27afcf5f1bf93e3e36b88889f1b17f44038ef09bb322343fc8dd89f0b1864220866108ce12347594f838bf23e0a76fcedf1bfe3e127c5c8831e2a232c75e4f89911a212475a8f878f1a24dc3c84f858e8e3c926e3cdc711013c9644384231e493afe229845d09093ce6239847908cd3e0e44688471d6a1e3276dccb11c2632ca76fc03311023c1c76f80371db6220470387e71e0622047c184ad11093e0e7c188030e8e0fa479c4edb806622047838edf006600dc7038edb030e06140c58f51083a200c44087e70e8e0fa475f8f389db7347c68e8edb027605827c1c41111093dee46d81629d7f149c798851c9e7337f475985ef0c361a1276dcedf0066220401880371c0e348468e859509c61d1c7918edb0b6210fc39287290e5e11b44448491091a08843f38f5509fe37f429685ef1e021bcc38288991c32218c79c4ef59b5a3bd276fcd2b1a3e346c6ff8edf11063df444681851e2a3afc715888508163bb276fcd1d1a3e00c401988811e0e346c69580371a4237fc7be888d11061d1c786871d1dbe06147bd4f81830a3c6a7bfcc8119061e943d38dfc9e9717f44238f4a9efb220c06681851e293dee4468f151d7e38ac2108eec9eef37f42ef86d69dbb3cd44408413081a3b742ef8f771bfa37e429384e10a013dde79a84131eed3de649688229eef103476e85df1bf2129c6fe4f75849223ac1224f7397d62fea7b8c4e71006186c7a04f6f988e38446244f6d90061f527b3ccd11ecd376644685f71bb23d827b5c61b11021f9c794866f0fa6391c20588849ed31acc35d82449e4f3c9c66d4f679e4e33627a1cf4311113d963cc879711313d8e2db85b10b823c6c4434f618f1e22327aecf5d090d3d7e6ee8ddf0cb93d7648184889eaf06cc7ab4f5b909212f43c44f5988a2116c2434f578bd2222a7aac88109fe371427e4f4f9e9e22027a9c88109d6129c27e4f499b623d226e3cdcb1b8e13ea7a4cf491bf93cc679888809e4b221c2b08f249e6f211c79b4f518e920fa47944f4f9b9a372427d4f4d895e37f276dcedb1e461cc41234f4b9e2e1ba27a4cef91bd619727a3c5ef0de13d164238ec31d9e36c46fe4f438462238c1194ef99b623be27a0c7cf12961f3279ece131e793cfe64082df19053cf618182d706420d1279dccc506ba331a79cc80b10ed3cde2fe86e89e6b197c49d865c9e671c2444c4f2799aa385466b4f0b910e212c7858f269e4b221c78b884b1e493cc66de8dbf09f53cbe1c58ee911063c5475e88cb100a2234796c7e70c363c8278bc6b91e2d3cae43088769e53120448884829e4f158c2b08df89e4b1ba42b185610bea37e2791c595087e1192790c86d0ebe1f4a78fc8831d7a3c544028e2b11963c76446875f1cb53c6e09c81609df71c7477d4f1989ce1f5278bc6b71bf13c5608b88829e27221c49585749e23146c48f851c9e1f1a2434588989e1b119448884629e1717d43744f098e621c741244f078b3a2212782cdb51bf93c0e44084fd123e13ea780c83f108a226277fc5f50cf13bf615988e305693bee3948731111208741234ef99bce37f277bc6f1128a1baa77acdef1bf93bce584815116153b7e2fe8ede9de319ec49d86789db7165476d4eef8bca209c3bb4ead9d5a2222776c88d1d6a396a775c6bd1bf13ba61c583910fce139c4018ee78c361f32772c8710c4a1f32771c3910ebe1f42770c18d02d53b7e394873111123ac41234edd8c2e176432f4edb8e3a11242324ed991020f4c3f384fc9daf07440e58df69dab222c15782b71a860b6c6fd4ed3910603341988e489da30cc4199851a9d9f1ba46f086ee9d9b03341644ecb8a7a150c7554ec9910612fc28d4ec78bf21ba2762c16b11ba0592761c6f112721bba760c8470d461ba275fc80710123af608888829d77) (ReplayFast.packedGroup 6 0x2e42742cff1173d39367268e85202a2d3a742cff516b93a3e7478e85202a2d32742cff516b53a367468e85202a2d2a742cff516b13a2e7458e85202a2d22742cff516ad3a0e7418e851cea297c73e4e839c462a2a7f1cfe31d0639ec7398a5c9fc7388c5444e679cce3f8c7218e631c4a39847fb50b7896e22127e5cfff1f2e37e41f28fcaa16b380c07880c70165408e12e90229fb7220c2938fda9dcf1f9c77350b39c060a1405b80b29fbb22042958fdc9efb37fc7e54f0791160b747834f0b8f2e1e647858f7ca16338140d3828303453cae70180ef019202ca70cce191e553b8e1c58ee29ca7394c44050af910e0b1416381449c9f383472750ad946e125451a50ab88ce242423650a982c6234c0b34efd9dfa222a853c51f11054296164888ca14715d444350a19c1e171284fc521110542762918882a13714144405099845e222284bce050ba142563bc888aa1271e2c44650918f262232847c78d1119423670a885aa117383430a50898f122232843c7911119421670b8396a107382421c50818daa222283fc6d1111141f670281a2a0f71b4c44450799c0e100283bc2af111541d670180b2a0e708d44444e119c2209f2838c2331111382e70584dea0df3804031506d9bfe00ba835c113110541a670681c8a0cf0adc4455065855a222a831c2b111154186165888ca0bf0b4c446505d85a2223282dc2cf1119384e7098344a0b3043c4415057828e221a82ac14b110d414e3bd888aa0a31df4445504f8a022202826c4fb1101412e2818880a09313f444050478efe222a822ce1710e53fee70c8876a0871dd44454e339c320e6a717c88109ce1f9c280502b807e0f5c4404e759cea40ac51f8a35092a28da815d02b1c5e28847198e2f144240ac8218ffb142627ec7338fe31c86398c7128ff71cc22634455898e9c6728345088e331ff5410e4fb808313f141066078dd9182140fe049808f1bed40f62c9841708d140ee132871904913b062fe8ec0a0732ae42978aba9ddf3bbc4455037851637da81ace1906fe0e6a72ac8830a4e3952752c8831d4a3ed42958dfca0671c3c3888898a0631fec817c7d1127a1f227fbcff7134138be7178a289e773cec665502d9e763322815ce2f1455390e72189cc9fc73f8c4ee50299112179439586cea04f1474441502586760c9c44b5023911209942f286d6a043329c3fe8ca8a03f2f3c1048bd0a03b2c242bd8b0aa037303c37f8c10a03314ec0998dfd202f38346fd5015968a3ff45a15013962e2c645848b0b15fa237c57a5011979e1a3c5e8500f90120ccc446500d819a0b42805c88702963f9c1688d371f29402608a8882a00f200c7cb87c8a00b1bec37b8898a007094c135824ea0030ce406f83009fff13ac2778df89ffb062c2de88869c7305cc0b14e6f828605046fb4e418846120271dc88309863c8a714cd931b36197271bc23d0dfe222271ac88b050e0c2c1574e3f859a2232735cdff077d39b627a84f11bf1386e0ff81f50489387630d87df0ccd38b63ef87591f5d389e5e7821517a13fe67fc8e271c5a387473b8a651c3639b47358e3f1c6a38dc7148a45146a291c4fb8e3b1c8227e451b844f139539064e889e51c8227e451b847113b539064f989e113e2281c50c8e41145939ae7358a011cde38f450a4e6d9cde38f47368a19145e38fc5234e279c462a3a7fccaa315423fe45488e2715253fe673b8a611cfe3a1c718ce23151939de73b8e311c5e28bc7fc8e6d143538c65218e2f145228845208a37118628d2717cff9142e285471d8ffb9cd227f27fcce691cd6280a734ce691ff23fec7178e311fee38e27fdce43139d3fe67f189de9fef26741f5899e9feb2d447078b529fe72e2c7068b8c9fe32e6430f8b9a9fdf30ec3a38c3c9fdb32743f48c9e9e773cec6638fa919893cee79d888a9ccb339470b8ce69fd733b470c8cee9cdb39ac5038e6d1fc638dc4f14e6b9cd63fac7218e649fd73f8c4f04fe996fa17fc5bf4fe7828a221a7f2c0c3023604527f1c9d9084a276a7f0cbc917b22f6c5e78bd1178623a45dd4fdf9bfa38246fd4fdd879a14127edc4bb0a413f5670281d31fa93f463488fd09fb321743f287ca9faf1fd43ed87ce9fab069c0d14fd38fa224fc3e54fd18d2e37f27e7c7531f9b1f843e74fcb887a0f1c1df4fc99c5610942b981449f8f3e9c7e2c43b087a37e27e1c61b0fbe1f3a764cec91bf13f06441851f1f6a36746fe4fbf91161dec499877c9f7b36b46da84829f773ecc2bf8f0e9f731b344444fb78ade22127dac8831e4636fc28f4fb38b06161c7594fb196122c2c2c588849f5f1f2c49287d29f5b1d543ab8df89f5713fc4404dc5910636f46e2851c9f5320ec4424fa7890a3c4c7d2c48f1bf93e8e04a827104913e86413874d10453e7e04a838b04913e76182830f112d3e6e2fe86f29f3304d407d838b030e05827cbc62d0c6637e27cac2db05ba37ea7a4c085011237da7a9c29d053637da6cfc3070622225a6b1c69b0d3a37f26b2ce0d1aca358c0e44f3791121b4c49986d49e2712146d484809f131b3c4444dc786ae0a1c1a64da18eee222a7b5c6f31dea1ba2785c49f094222627bec79d0f321e5c3cd8dfd0936127444c4f1f99021e7c6414f0781723bf2791c51b11053cbe44582dd01720aca695c2d311960b32690cb0902ae2c2a68dc5470a86))) (q (q (ReplayFast.packedGroup 6 0x220a82bc88d20ae417416c8f9505ae053c44b51e183c2076c6fb51df826a04dc6fb51dd8cfa24d433f51db87be19f28ecc17301b605927b8c7e71ee1475e5f78bf2a3ab2db47ab8b6ea3a7211c1b6888ca3a32db42f38b6ea33b0b648ce51cf8de636b437451cd8bca1e028e5c88b0ea61f7c2588eeea39305dc0b88896a38f363c84e51c5920219928e1c4b10f3a410a8e0c4b3110146fe6038c18a37b01948374fc19af235d46c88fc0a37706348dcc0f502c146de0dd907ca36b17bc3798deb0d053c6e0c38f1aa3673acc6fe85ef0d0546c612e8246a35f41246ca904aa35b1f6c3f28898a3573ffc3e54e2f9c5e46a64898faaa34f3ffc82451a58bfa1fe434151a39c6e37ea8d0cca7068232a28cfc8011ff5467616b8896a33717d42ed8755212d466612588e7048d465e5738afca3271524826518da31a24d48c9519187a246428cac7e70cc1464e1f088030cfd46463f3918f8cc224bc331518d87c2200c33e4f8d87d23e32782c4230dde3b3c78284869c3b3acc6fe85e11c39462e20a86d8a30f1d048c351899d5637f42f786f2a30f108c1f48480a2b70f3c330915b1b364616483846aa307022c12e824aa30336846e49046a2ff05844688166a2fb0f44330917b9b3a3eaa8bcc3c51cd545de3ef91758bca45ce32f8d970ccd3dde4448ead1d5610547bb5171879e123c235516f91161f7c3a59156a2db123420e8486a2d70c3480051699112179441c8f88a2cf0f4c3f6865ea2cb0c8c18051638e520f4c20b859d08c9458627384f71c7222028afc1710302059a8aece2b21113ea641e8fa91111456e6cd8d9708cd4566246841108d1455e445912d226d45564458313110212cc3f79050a053222441c9028a2a7403c19c8678a2a31fd43eb87d2a23304e488c514f8fea1f643e9514da01e0cbc33c514b879239aa8a4c0e51bed451e2eb85eb212d3e1e7c3888ca28b19e433e8ddf1f81450e1e58e6aa2830a141418df6a27f032483a513d89e6200c3e4513b8826123423451399bfa3acc2f88682a26f222c82390510bc244d62588dfca26741446f48da0a2631d3c3a88df8a25f176c84b511981164462896c79b0f3a37f2792c8831e4a3af2895c4ed0fc21f5281bc289206d44a60d2907ca24f04fc09e8df6a24b06a483e5123818e41d2890c299052e37da88fc11b023e37ea88ec28f22370d5c1a65119830a05cc06d816c9a5734ac4464fa99f520d744455117807203e4836511583c607946fb51138eb61d746fc51118aa62212887c75b221b17d484b510b97da2fca884cc6318e9390e62b8c331c85441e6098c22a20b2fc4602510397e23002880cbd317c943fe7f88bbea1fb2eac5df4ff397562f127facff51fe543ee5878b22a1f32c3c59450bb95c62be2861cae315fd39c67388ad29c47388c5584e89952e2ac2742ce2315553a2e54b8aaaa02b3fa480a8bd49fd33fc47f48bc09fe33fc47458e851d122dd27f8cff117593a2e8608e8b21862cea860d0bf21822c9285fd0bd217e2c4285ed0b9217a2bea85cd0b921762b9285cce7121722b52738ce791ce22b0273cce231cf22ab2711ce811c462a6287bcd091a0e37fc0258ed7005d3cee3a182769ccb38040428069026e018a7efc2190d2a1a6410b8fdea03314d409690189c2f167c70b87270fe220dc4394fed872a09e2734c39302fd39de73b8e689fc739dc5128fe31fda28f2740ce771d0239945134edb9db63cea864cedb2191431686290c8a1eb31f464750f398fe3232878cc7d191943be62e8c6ea1db317463650eb98563892874cc0b183d439e6068c1ca1cb302c60e50e397d62ff2870cbcb17b9437e5e68bdca1bb2f345ef50db9ce62eda726cb2f1c9943665988e4ca1af2c1c58d50d5960a2c6a869cb071639434656d8aee9ff33fe456650cf9ff22b2a734ca251d0139de73b8e6913fd39de4fd8a129d23337c7484e7599ba3a4273fccdf19c53a1e66e8ce2a19b433455a4e31a19a2aca7fcd0cd1ff22ada741ce83153543368668e311d0e39fc73a8e7714c543367418a9ea1973a0c54e4e9199c23a42793ccd31e4d3cee6618f3aa193330479d502d997e40b2863ccbd20593b6e64d8edaa18b326476d4ff7992e3fda7f7cc951fed39866498e609c4b30e47124e63986e398a7b7cc351ede3fbc6204f6f9ede313280acbbd1fd33fc45d44e7396f639ca73dcb791cf539f65bb8e7c9fe72dcc7424ff19d123fc47f98b711fd22e027f9cff3171d3fc67f88b9c9c9b2d047264e8f967e3a3a746cb3d1d193fd659c8e8a9d13430c7448ff5166e40545a34ff59fea2d52861cb2121832c3485fcaf7217b2b8485dcad121732af4738caa91cf3388c54a4e8194763f8a711cfed1c463a0473c8a5b147239c2711ce23150d3fb65118e6593f6283a733c98f1ccd3fae4c68e669d233a447f58e6519d53fae7f58cf29d233a447f68e6519d13fb67f58cf09db73b6c6578fed19493b6e76d8cb89fef3fdc6568fed19453fde76d8cb69cc339846558fed1941398676d8cb49c4b38947f78c449c4b3dbc6284e639cc63fbc6214e639ede313a721ce431fde30fa721cf6f189539ce7398e431fd22e22721cff3172d39ce7f88ba49cf739ec7398fe9170d39ce7f98b949cf73fc45d14e7d9cfa39ec7f48b849cf73fcc5c94e7d9fe22e82742ce851cfa3fa45c14e7d9fe6) (ReplayFast.packedGroup 6 0x2c249698b0aa65f04bc0988896a16f42dc25a8880a65b4bc4634532b867239228aed15d20e94ca62098dfca64f2234198905ca64b0b8c3cf888ca27f03c489f53238e6e1ba298fd31f11154c8644690911236423a98fd095122a411a98ecdc1213d4c6e2fc9096a633220c83588ad20114c5e312924ca62b1f9c3ea53138fbe49aa988c8071cb53e6e39b8f9aa4e317e42fd905ea227222c6fc911324e14c3e0c98e48a61b4bac44350b7817642dc445530ba0222f5a984c25d044246628b9c66722e637ac6fe5297a52e04ec44352298716022c9145219910616b490c530786064592982cab9157604b40998dfa9f4b12347d25303890a2434244530187d2121297fc0bf20e94bf66ad8dfaa5f7220425987e120914be622184689fe33a5c8d84d479a96351c75e512fa22644ba730c7250e5e2262721c8891056498a875cf572532425a741c88924be41fa8d0d1a1154e220c4408a9323f63a0c5578ac2a51b4a348754feb9fd64a347215021a04239827b7d28d1edd432e8d090ca9feb47447fa4e67a34247447338ff1178939f68e88e7ca17f468473390bf165139ee8e88e7aa1b7474486d4e31a34238c297bd1a11d05388e73391a11c4543368d090cc9fd346848e88e671fd143fe73391a123a243fa85ed1a11cce42f280ace672342474480a8be49d0b399c8d08e84a183468473390c0a5eb399c8d090bf164539c68d08e671ce139e68d08e671cf13a068d08e671d0139de8d08e671ced42e68d08e6721722bfa868d0cf21a1431681090c49db7408476d50c9a04243227fbd0211fed3fbe8108feea1df3fac87750ed9fd643b2731d28d1cc538969468c2d1c494bce7f58c58a5e33fac62d52ef8e5e41127abc5e71eae2222976c36b065a09cc0ca837d1c654bae0659074a5d303bc0798df6a5cf2234972c0cd20a94b8e04b8099206d4b860b488bf02d54b7e4448df9259a17647c452dd887a13d48a552db81f603f46fb52d98ab2154c4438185253e22fc0b452d7a0262b7457352d58fae1f7444c4fa79af20f747d352cb91023f741e6852b25954b4e2c485851bf94b469538e11112d47962fb91e4a59f41fc497907aa59b1ab43578df8a59724547d54fdf979e3f7c5e852618e364982964c3e9100e19e2963c39110d642a2962c1d303ae37da961c41f0dd94b06435913c9e87222412e8f42a57f28dc24a8a34a57b27dc22189f8a5770e2c74a52b98e9a44b48284ff9a2263fe46fc52b781ea4ad60c28168a56732246458f1f18e631da958c881078e4abe2ce9048a55b320493e8c82a557399c8d08e791e1239c481c8aa6a55305cc074816aa54f080c1028896a54b1cdc38a52a391060614950c0cd20114a7e2a98559110e04ec0c2816aa53b407c5e1929b974e2eba851c92721454a6630b861d1bf14a5e2aa8884a52b1f9c8d552938c361f3a948c79f05ca2232947c7df0fa53fe64458827251717746d051d58e861cdc7ba50cfa342433c8ea8aa51c964a2c7fc51d59c623fe2725d1fb15213fae629876d18a9468652b91a114ae29647f58e4b11093fae05d8880a343222c85b8a58a04340844468ca92342493a733ce6707aa3faa8e8d1d123aa2222946cc310e6230ba945ce832199476603f818d23b14a260749287865e0c02942c44d07c6450a941d03915254a0619790a4a4ff022c8d8527d8f5e1eb46fe527b86820cc43e6527981ea03dc3e5527786820cc43e952758ba617b484b522da45a421a939c88b096249c62ed8da0a4df112c2268df8a33f21948cf4d81a0fa48e40de88030cf1360e6c18d81090149b62438d8d090149ae4458dfd226e17846f68666a4d3123c1e7917124cf241c23352658922124c44c52639112179c930c4171f11497e4848f8ea4bb37ac6f2907ea4b737f41ef8fa6a4b3220c40183e91cda451292bc48d0836121a92acedf008641b2929c331060149462ce83d31e19493e4018882a49b1f9c78c524b8bfa1e52924c8810fda12cc78152478b32168c787524591020f4c3f38fff1ea9490e0d49238a483200c1f486789e7319846f2865ea30b11cc23c91851e7148fe441804d11060cfc06680f31c9148f644084e7243d48ee2d2859d02ca036c4405239837241f291bc7df111548d644581ab0fbe3682919c03b20d948c66cd8d9708c548be2118f289e233c4444150279b82409a916cde3211148ae1a7834ca45305cc0748164a38b4714333500fa01e19f2913c20d1bf548961b18896a4470da41a6522180e2399290fc8810a4e12b47298901213546f603791bca43b0c0c44b51b9830a46e290dcdab1b66120a6d6c5271bf946d637491b50de636b46fe52198a52429a90bc4251fcd4856425921388461ba2908cc8919163cfc6388c76a41f075c0e991dea41b175484b4da79b5e369c241520b98ee3212904cab902522aea903d039154e3a2a902c3191fc70d6c8424e3d90ba385a73bce771c7a3f8a8e0c17323822212901ce091d6548065d78bc2a3ff2ae42a08abaa3fb32043d78c82a3f72ae40918abaa3f31a348c651f7884237e28fac8830976421c6e6909ca323223471f88e520b945ee1e8917b232147ce6e5904aa3e322042568541209547be37e841d0ddd47b66328c76a35346a482751c79d0e39d271dc8831c76130c8e351eb957214ec55d51e995be2b9a8f3c76923cb176484b51e38682)) (q (ReplayFast.packedGroup 6 0x425a807c32f201d51664018e6d0fa9515e3af87f90fa5515681b830b0601514e389809b048d51460c28160a89f024c024906ca30f02542219186a89b1cf48a2544b86aa4212699c38528754d36401934c9a5f34bc6998fe6a893033416a544787d60f8c724544587a62202a21d2970ab2154c8dc8886a883108c3a08ec0a2e735cc6b7888307d23c8a8f4cb17202640748f44db19b621b243629172a87f4c949488dfaa727220c1f09392a87b4b4c442543ba56e22d48dc54399572152455d5437979e1a645e85435962a2b7485d536da35e4db482551878b6e461a821c6cb0d92410aa19c63107ce19e2a18c88d2112251c8495227990a321c78f8c612211389e5e78bd11c4e489aa17d09b1202412a85bd0b7110950b68f79188a8570f8429590a6a6534ca444454118a4e222429594111b5950a66d684b31c89509e9788e8a9a87350c833542588421202994d3291d594fbe44486f927dd508e89685f321214a06940888ca84334446858eaea83f478c3fc8ecca83b03dc7c0541b8ab615746fc4d63979e358c5e85419911a0cfc76654179106061407a8ed2a7cb4f9447e913aa70b05cc44088392709433659a910f166543be87790cd282a2aba866d0cd158d505655c8abb154e236455251e3a3c61fe44465413a086251c6d0541188263ab2a07c38b01163dd26aacd531aaa41c26adcd5b1ab241c2a06c1b520f9502e2ff81b90cf13b3644683691d994256445909512624142a04c121023a225aa03c6e912821baaa02c7d312461f22a01c55b110950066448c0718f230649d9932ca7ff2a4c744888115862b148fd8aa51d154ff604581731ef54fee4418ffd07d2429a7bdcf7b02c94f9e0e693e6a7f3213c7fd4f23910639b479153f78d6e3b1a9fac8031e313cce3808f32a7e7220429384af20954fc644684c30ff642229f7c5e31d054fb67558dfd0be61bca7becd6d1ef94fae7cb93349b6b36d423153e984be225a9f3c259049d4d969669364a7cb104c246846aa7c70a4c14a93a2a7c31d049174f7d9ffe3df29efc3c708d9434e0b188b902d146ae3f091aaa11b20bc84650d7a1ae434c5848b0b16022bd446f8af29ce7222c4148da09b5f119c6d784649cfb24ac41152f194424af473b5057a0ae221a805d00b1119389671292f0a1db38948764e8d9d1a39f2718ce31158d43be8668ac8a5e34bc487751d1a5e231aa73dce7b23a239cc5dc53dd9cf62ed29edce7b1765398e6148e62a747025c9d153d990ae0db444351e3901a478a887c5a51109374e6e9910ea73f35dc9cf53678bda4d9a9b2cd7126c944be6b8912ea7af1fec3af924ca5734ae44454ff99ff2222a8fad1f51119490e0ed821b24854ef639493bca72f35c49cb4e599cb2223270cc8011c314b9e4258887108e474c973528589ca4a129eac17302f247048254fa79aee3e9a8f2c61723c949760b981792382412291dc5932475479e31191e6a46b06a491a519b8c46466a8b0c4f322c144661c39118a2ab0c2c8aa525f8d6e443a88bc1d9222d4036446836920194ed60ee93b4a5bb18a496e533387c64cca89fc295227d4b3e96788889bcb37944448deb24be4972902c26724094f4e94b8e1f0b1a058272fce211cbd3a268658e88a7a3177436c5391a722221a851d0a3110d4f3e0c38886a79b18dc31a8df8a797211c41153c98fce3ce29e3c5e50fbe197a9e2c319062a225a9e1c293052a37da9e0c099048d4efe0b78d9ea77b105c9dc53bb9ea641f29dcc5e510721b629dbc5fd11194ed61499238a767309c73153b187d23c8a9d7c15b02ba091a9d6c8830ff63ed29cfd39f11154eae026906ca753153c6fc53a78ea6209c41153a5870e447404c9198a74702646fb53a184de0e04127539fa25a12c484a539d91020f1c97d52dd87c64b729cdc3e322954e66446879b0be6423a9cbcd6d0d4217e49b252599106496492053958ebe1fe472d52598bea49629c9c52b213d4e460c38ea0a71f3ff48bf538da0c6419c85b87e920914e2e09c9222a713153c6fc5387851a0a3c6fb511da23644741468df6a6934d244425385910a16842599348a6972204445934b25f613bc7d65383a696222a9c0c27104a14dfe04b906e9f8f37e47fe8187030a220c1f18e6d1f6a3f1a9bec08d012237da8b3c5e522cd4dee7d68faea51b4a3487653799e3e22329bbce791ce23c248fd8aa4a6d74dac80d88889edf3054979d2f3184a3dba9bac7a919054dce55c8d1f15754dc623488fd08d536b62958daca6df0cc4446536d9b9a37f29b5cc0f04823042959d2b31fdd4da641990449eff3cfc7bf888ca6cf44c42eb9096a6cb3eb42ee9096a6c72f3c4748bd09fd7083c1098896a20f441c7f55361912e0cac0908ebc9a3b189c68e535f9e3e31dc6308c64a6bb0fa433e532b910603d4995535b8e7a12029acc73d26af1c6c38a535584b222227d4cfa911094d4e44682dd018a464272cc7f91cb14d4607180e71bed4d3e3fd934d9cda1f229a5c4b30fc236829a4c9271f6d4d1e8ce80ab015e3e529a2cafd16254abe44083d3255d4d0e04b91149fcb3f944415261a4c2222270cc5bf1c314d066908ef3112d4cfe8528d5720b94cf635886b51bf14cee445882925714876184921ca0272c648098af315f94ce60b488b502c14cde0d281eca66b0f9c27283c71cd54cce2728f7ca663) (ReplayFast.packedGroup 6 0xbcc80088830ebe110c423855d104639b4a0d87c32735510639492dea61b1d7c17882f723c6211c8ae92dd2835457670285f922ba4e8a768c33111060fa417882f71e4642cc9758e2b110e3b443e287bf1cf93c8e19780950662220c1f4844323c64e8c70287411e5245b42108f2324b236ec7cb54f1a9e22234986813928814c3617992bd261a221420b82f71c7253c4446872928423602a70d4e11bf9403e2ad855d25bd4c3604594f1111a0bdc44284170e5250846c0d41b07924b747868883221e4b62a10c6a30bf2479aa20d441110d534e1b0922aa9e34a5ca784edf9dbe534aa78d2bd05ee0bcc394861b29e20cc444182f105ee508419888830c360bc417a82f707d2360498654f19c72058c442910f082e53c435d821d201d53c644284170e52221430d82f30d4653c42a98886a9e30da46e3900e9b031d046c05421a8424c32a77c16f030205a287fd0ff295153b66c68462a9bb2234a6e8df8a9d719fc48286829e4f05bc0c18168a2970f948a5500f8662220c415874107d23c347c48641201d4c369d19187016e4c32930c5dd24c1399e34a8dfca20317f43a0842310a6501a913c88d18e231dc91351c798064ecc60a932d25e631e46328c8918ee432464294871fee471c863d0c71ecd4dde1a78353112d4af62ac88849bd337a495e9376a55737a495e92aaa95352a488050cd9bd24af48668e66a17f4af46f490bea1c752a48714f73a9523dca711d2bd1c4543fe95e8de921fd42f695e8de921793a1695e8e84a1834af46f490c0a5eb4af46f492f49ce34af46f48e709cef4af473b4f099bd23c2285ccde9257a42e2868cde921a1433e6f490cf15b62bc2a43d4871e4d3d9ea438f66a9d352a45f354e79bd22b62a72cde915ad538ea548be89edb13cc3ef886b0ea6186c7b64fa18ebe211c4118fa11f5241da8b4c72922d140563179014a9c317c489c89050cfd537e23a84770cf13d7e7af8486a9bb3b742609088a9b73acc8ee54d9a46219eaa6bc74129ab0f9433c4ebb8bfa42427ddcfbb1d763c3aa69c04120d9534612388bb049d533e1f2874122a5533613880950489532e44684bb1b9e421aa64c88d09761e7484354c7807643da83ac0b720e936f642993f0a89f00eca274dc1911a37047db8dc91b7a421aa62c7412481530e05e9074a07f40fc12250158e3621bc22492a49b8337046e78f609fd337a4a5492bd1fd244049b19014a9831db43af9253111949f6a1f8e0924f9383e7078896a97f50fc83054bd895639caa55cde9257a3a147848e4b1ce140c63af9030a2f30f648bc50f9a1f23a32a5ac3eb1c9136963ef87530f95520639e93009c9f0f446fe4e958ea64a3a9b1d3631775521ea43888d199a21546675487999a4f6466754a997c252a45f086a717c552a6444822117c5404e58190129cb711a447f846ca69f15ec0aa88869c5338a46cd893d0cc948b627b80e1110552be05b91229bd34a5c56752d7910e2bd458092d69bc3022c1308246a90b52144448de11bd21a8c7415485a90a2234a5787fb245a36eca4194a110361adc9a754af871652bc3a192dd1cb552be6f494af2952521444685f3290e3a54727824f04b252043988da52969393e35d94a09d2b37a4a5494af290a22342f994871bc23a5435d821d0de6208c3a1838d1ee93a561c5888d0be652bc6f494a9290a521c1228743048e3a543988e5b1ad60f24a4186649cb7378444685f30de63c5c6dd87fb2459521e446861f290e201c72d8dbb1bf23c5c84b4da5910a156c6d254b5911a37a4a5494b5012e02646f086650cce24041e48881110a506c70285ed27464c8472787a5111640dca5554859bc2521444654bb87220e1c41154b9a65a31e2a5bc62b0c6237e2a5ac7e90cba0f4c440830d2967222c3cd90469c6b222c0d88e34a29303b48a454858be65212a58d0fb1fe952b644581b1295952be43494aea40b05d490254af8d6637a4a408822a95b0d5c83354ab816e3bf299ac4470c624cd298fc88b0f364c7aa54cddf1bda4c82a48c38b2921529e58481531615529604580db02e64a7a9a2c15515ba2c2c5739344a947061c04a917e9bc337846f79320a94322342f993211bde3e42a4fd12d111552761c5943aa93709c40408248a33f1cfc8cf54998dda250c37554979bf24cf484b5495844e09129aac6bb0d661a8c9aa824ca9271c74398824ea92302548dc4e79a57a288495f8e789b4b1f0ca418da510453a0695e8e80a91f2ba457e94349bd337746f49320a9032234a4088850ff648b46dd92dd10421574a0d9483212d52361f487410d09522e9ed8bc6a913222439484171f71521e0ef88070c3e0f9c8ee54859b4a368c37654838c4618a46fc54818be62232a3fc88b0fbe411a740d2bf1d014a163139284a8fb108c37a547b8ff61d2c3e75479849e22fc126547788223eda843cf611272421aa3ac26b04ae09229f4c25527d13b564458dfb035e3b52a39ce8d16262c9aa38d0791bf951be1a5834902c551b66a28dfaa8d7130c3ca5469816e41da69ed0991a7a41caa31c889082e518aa33c0cb21653a368668e8c9feb43347fa4e8fa19a3a3a86cd0cd21b139368668e4c9fd343347f450ffa19a43fa80ad0cd2029519644583570502419aa31c88910563e22a30c5b7110d517e4948822a6b311049ac545d88821c7438a545b8c7e)))) (q (q (ReplayFast.packedGroup 6 0x4832a65d15d1bf14c5630d9314a2bb37fc7e554f1a52e53c4440915d0b3a22128aed15d0d4653c444082f105da0bdc17991e3110a105c41594cb110a20ac20b86a305e20bb417a82f705e6478ca6092530672223442385fd1b824fb2a65c88309ce532ca78888109ce221441594030d460bc417693eb28224b2c1159077216e3b62a65c88d29961d7c423930d213608ac83b83d3216e11bc7ee8fb7290a36ca9e8c88107a61f9c7aa53f39102139c3f093f2a2bb1a8ca78888105ea0bdc17991e322ba4f4444190d3110a105c41593fb110a53c4440940327a2220c9f5914ca7f72234a65875f108e4c34411886924fe0f4c232514d8aba0fa43a08df91f2e17d48a650d3a9e222049e8888309ce1a8c17b82f323c6443c2ca816902c6434c7fe93fb065e368c7018f22a7f722343af884729423a943a0916ca85b1d04a1653d18d460bc417682f505ee0bcc8f194c124a60ce444688471e3a17f48488dc327d9457635194f111020bc417682f705e6478c8ae888309ce221420b859d10564f44442882b29e222042ce84172806457444186a305da0bdc17991e327d64b2c9fd888b28ca0af46e353fba61a35dc40c93faa7a3532c986909b11160d5c83b90b71db14fee440888328064fac442882b0b3a105c27391e31afe149c25693491f6e506c96985f50e824fec7508425280d4b2e442882b1102167420b84e70d461f849f992cb1d564f44a0d4ea59caa220c6fe83dd1d49457635182f105da0bd417b82f323c653049298339111a211c2fe8e592122370c9f6c74123de17f43a093ed07be3bc29f5cd6927d54c3644084e720f63ab437b86fb079a5184232846f0fb61f9424f930d11323ff42d99338a997220427388851ca612b43d894cb1f6d426e44084e7110a12cc76c51bb812a46ea8c6c58111315046a7888810662220c273832f110a105c74d9411231a220444184e7110a12b41e9909aa31b3ab41e6946108de1ed46cd918ca5871bf4961517390822262a26cffd267145162d485b923593e867d08884a2571d2c8954fa1907236ee2599348a887025478d5461910214ac1e68faaa11717cc3d2908aa6cb22142a78df8a30f2a948c388829b97364c23454f1a9e2154c44254f1910a53c4445855b0aba372c7e2843d1f2e17d49b24dcb9b960bcca30929722fe3ff417b88871ef62214a2188830aba156c20b910f27fa53c444588270ea60bd48f18e5b091a123c6dd8dcb110e0bb417a82f305ee4ff4442841729e2222c41382f1250e3e844464dbb9f2e0fa46e28dfd0bc636ec8a2944d0e863dd412294df0d763a6a6e5c5591109409e813888c9ba71cc438d82469b7b17f46de51879d0a461aa6fc7310e360922886c5dd221945a620b91689b6736cc6fe4d818e52179432f5397a21e4ada6ddc7c70f6e411c6f68de30cfd4e6e9a78dfaa30f3c249418de8a38f1d147fd50158d3e405292dcd7924b53f865dd8bb11fc22f0ca71930b17ee471aa30c44329e2222c17b82f323c651848c3808b012a4e6c4418dbb272e22127e3c5e51f114e5e2a988870aba156c20b888d104e1d4c94b884729924e5ca428fa51f8e396c88781689f8f3ff46fc8fc707c6360295cc88b1aee35ec25892b89b7718cc316941b110952ce44585e329654e6ea30888d29e2222c19c939b23c617f49cb94d71b754e6e319862d1b77506c44253efa7de4ca28c3c5591109518619783311106518404a83e9011653c44458827252e110c17882f705e6478c3519187110e36ec7fe8169110a443c20b855b0aba396c9cd8f9729be4bac2f78dd3216e3e947368dcaa63b378ca754dcb9f6e372c98e4dbb9b4636ec8b954618ab22212760c5dd24bd474e8e9836910453e9e7d28fa707ba3606487848aa3eb4f3439d8714a38f301ca748c1917e6471a6d1c74111060fa42408da324b33e5c92c4fa18e52222c3a587df0bca45c46d091570ad64562a10cb091625409e4298e58a61b36346cc90a6a57b38246fe54f1a52e53c29acc8690c5e4d62a78d4f1087a110495e930d05ee0bcc0b18885082e20ac887917f1ffa38e417a91e30ab6510c2a9941b259a220c44383e9030e371439485d923ce3c3480786d90bd60f3c7ba8dfd0e863ef26e2cdc5204e3edaa78d4f1257a4c34179888522fe3ff42ad94430aba154c7cb8887030e4962813cdcb204d496644183e90e823c4c92c54f185ee0bcc44282f105da0bd4943855b29e23f14a10888ca9e34c3417b92bd05e6058c8878885082e20aca7890b71f6e0bc417a82ed250e22343af9001110638e48f18e5b111a211ca6594851f4953c644294f1087a3e82a78c6a329e13e86a0d82f705e60bc417a82ed250e508444654f185ee0bcc17882f505da4a1c446875f2002220c95e930d02c6221420b882b221e45fc7fe8e3929e2478c7d088470f8a47d4a428fa51cb54c363519297110a20aca78930d110a478c6c08ec1016e4e8c70294610f864572a30d4f1110a20ac3af884710454c36446930d0662220c17882f7016e4baca308ed0a61b156c9cdc3311106110c9d18e050aba37e47cb8e6d273545762fe94d728353b066c0875f110a20aca7882f105da0bdc8f18fa1108e1d042fe87c31d82535c33c847f28363b448ae4d81a9e222144158d81016e0bcc17b82f505e20bb48008883250e4c344424d81a746381417a82f105da) (q (ReplayFast.packedGroup 6 0x3942acec88706d2566e0668fe6a8930da4a2452e5910e0da4972559986264002903ce892a0e481ca7255979d6a4c6a81fc271207d56560788df6a3cb1d948f2559396263a3a7b0d091123a3d82ac8c1e903d6091aab5d3db2ad5563e1e7848f08cd56360919078a9132504a44558b97b2538aac4c17521093d9e30d8f66ab0f52c480e8884ab0b02540c693d2ab07179433455819776404487e4d6384ae09b41254e279c4e38246b1557f84ae4672abec4230ddd558e74b95629ff71ce442885b91ff548e60ed9238a8cb0b7ca3250bf8fa63d0427a8e469d231ca4a315487a90e3a42a92c6ef126a1bb2810d2cd20413e363a08f8ca59317f43a092c8a1f343e4a9290be9e270fa478954e19d665382986c41526193e9e6bb8fa6a2733acc89c83df1d6d398e60a8e62aaf74e8c7c055799f4a396aabbc58f08d155d607493fca11b21048465573a7ba2f1a8c5c6fd2315508675991b307c24772ab8ce011ea5550620995409c77220c2618e3b213a55c46fe516d88261bf436c51319bf244c42558da09ceb177498d4ebb911a211c75d4e879d0e39d2843c88d29921cec8438fa722da44b292bc73b24ad5456a8a9420aae314c42998898a0432074810556fa4d23aaa9c0c1cd270144363aa910caadb39dc745556b978e55a65ec94e6aacf2ffc8815565843a558e12c94d0aa47088c11293a32a454426038906ea7df20e49f752b581b64ad2810d1e30c361d4c94754f787d216dc9f04edb98ce31dc6458fef1db6521c74894f7204232146438f3f18be4422ab0cba72869438e2fa91e69cf7302460c54359fe64044a804ea9827e3aa2706c90b21013aa644381931d51545657a88872a2a3834a1a53299af635d49945503aa062ae2762d3511d8948e61119238a297187421e914aa6cf35b46b89366a1b3436473d4e4d9c9a39ea86dd0d921b539fe72690daa90f521c73f4e87a90e3a1aa71d4e321c53fd6a718bf8a9cf538c5fb4e319c62539a877d0ef29cd3a3e5968e8ea9cb2b14a72538da0ce4e32807c929201d3f1e7e38888a6b31aac9ac53cf8ab24f3a886c6a12219514e1c894529efb35a47be539f9af64e7a875cd711ae643aa897cd6d225d4b6694b92d89a4b09fc06f830d24a538a6887817c9f770a3c7dd552986ea54a28b4d1691111467e2df919ea10f421c4464d939b2638a2691cd230e86349439e8f74a4870a0c92151e78d5a479a72ec3eb1cb9531e07394c6aa7754ec7fa55459dba5512aafc21d04ba4662a27c1d7289d409e44684c1204d557609e813f25894da63969368aab72234843909110aa3f2297ad2f51fe9513e06e944eaaaf0894aab55599fce34dc82a55579d5e4e1c7dd4dbd9b7a2232aaacb1321f154c6a98948eaaa72ffc6014fa79af23e9a746c21d1cad42fe85f8e8caaa3222c3ef85e51b41553e39b91a4a9e317f4a785257884622344299257090e49b48969087212212f42f98fa4aa9b11142238df8aa97361c6fc554984ba3a5c8cc55478e76408a8c6c41d21053ec65848b0b1f624632aa2d48321a637e2aa1c5bf238d550637e90809e133c24861553f839a3e8aa9ec187027245faa9dcadd25e954e610e93e69eb321a4312873b1eb154d67cb9534a3eb1c6c22091f4a05b3fbc81655378c5e54d29f8c88d10a617e43b093f0aa6b17f4a625533910e214c21185b70986428a8d0d1a129c94ffe9ff94e4aa635494589552fa01e2212a96c883154e47ec7f4552b84b20932977c85d0fc6168c9775063a58a48ca9a2cfa51f8a11aa978d2f11d0247645064e0d9e1238349a293049ecf1d4c947502d9db64084a43902d1cfe3d9c74850679116419c4629062a98f0244a63552986360d4c131817b210952be06c94aeaa4f499472d5525a03a2bd287dd0fb1fe951ee3ef947aa63b22342f8931d21214be68bf910f25f1548e9a88162aa432c24585939b82a64e6aa8fc88d0f3617c48484fbb81b23eea89ad1351f7d545657a8b13286a5454998551d85d2419aa8dcb0916164cc40aa8153202d54668e88c78aa2f05bc0b650fba9f243ea733c445088e4d927ead3871fa950de5e78bd1286e399aa8ad1eb1e1153a63d092649b97372c232530ba61653a2a89c08b1c7154465e19500a63b37b498e550f815a4d1aa86ce472a1739b4817550996563a3aa1fcc81287e320aa83cac329c954160719466aa07406455d550197ae53a2728ce51225953fe7458f08a9fb12f43ce84b10aee382aa7dcf0915d153e678490baa9ef40b47b354f597622f0a764c8831cda3b22a79cbd729d22fca7e3c8271f8d3b462f2947e9e4744b47b04da3964e3a329fdc74b251d43068608ff4a9530ba41758dfa9b630f3c330527d990249f4641542ba856220a70ac8991c2a502288bc04900fa445a7ddc13d295d3ece7d98fbaa0471c643128714a05309843ef88392052408c20794831b61509644585e50fbe20e46d05259910649641f48741284943f687e94a8a1a7176498d4db38bb2426e2a785511bf14c3637e92cea29b18943ea54f19f2e535aa67c5fd1f2e533a9a7cb09269e2c2a9e7d2970aa64f3c0b052cda59a2214a0194f10662220c21e914ca597366423152cd911a1d7ca0194f1087a3f1496691e511195046316941aa9e31ca4a7854dd911a2124a6e53eb830e02540b053ed879a530624790aaa7af520c9eb520d8bda) (ReplayFast.packedGroup 6 0xe2c30d8f1d0e824cac1f5804d03fe386c0fd95d92bd6524cb19915b110958c64408fff0fce58c2b25c883030a03d41c5833903be45ac14495d927464eac0268f7b02063af28adc88b0fbe1dac648915b105212ac89992352c7a4ed495c888cac9359242ad8884ac93324435d86b30d462224b2486b70d72589444388832c7e186c4a28f1d030a592c85a838b0e8252d4a0b83eb01ea0cc4b118df91bfe0f24a5591bb25da534404a91df04b61cc412988851ef648ec7b48293246e352c051925320fa357c082940b112e1eec3fc8363273a415c44554ab8d6e1ae46fc86a317de2eecb1f9011174e324435d86b311125924b1288871106186c4a28f1d030a592c85a927f141a3a0486590ef219e569457690d725ae436c8708f73163e54249ed838b0e8252d4a0b83eb01ea0cc4b118aa715ea30845108f7d087a4afca78914b295622045498c730f6e1efc3dd948f23f634948ee94d71b4654ec442888b18be1a3434385ff0db65914414927d2c7a2ffc608848d21ca44dc94687af21e2416c7f082911975454e3469078a16b061464880f50716078c0f282fb23be57649708e03216a3f2c07f8880a96b221435b86b9128a22343af8e590c363244b12888711063c742fe87f901ea52d43a091532a96452ca0d554b9b72552ab25cc91110603d48048f1506620fac3a0888d0bfa454ab24c5591109533e2a48faaac8306bc83356438c923acc3228dae9e3b324471580cd1e3a1ee472c563fac4a221cb1f8883030a58fcb2186b70d725904a6786b30d46251435d888319220c4c6fc875303aa222412c92bb28f258dc44694f1192239640ff9648a34730449b591a2ac9338ac9955647992218a48bc8e6b225a0fac769888cac87533c35b86b92c82590ab22c6e30dca1222b21c8811ffe37e41e38ddf1109590635b8d6b28362212b1fc6b72c7e35aca0d8884ac7f1adc35c92dd1bf1508e6be8d79111a1feca11563d9f4a37f420e8488ac770e2c9f19286a4ff0e2c93f54cf8d761acc64881d50d46222495d80991116025c81b830b0d721adc442941b0ab6533c96e8882a99f3244b1b95b1299e2232b1cc8810b2a0f4c824563781ea0e2c9f19252ac6b123c7d2848d1bc644da9dbcd25276d3ce66fc94831f8a0f2479c8fa508cd543e0238ebca68f4d1ca8780a91f29377e440859d25f537766ee8ddf0cc558ce9a1809701324e8c81b9124ac6312a4957562f871658baae7c27f0716077cae7562f83be5332a6dc80329b558b66ad8d5520b53876444825d00d242626d8ceb30c3636c470e562b91fe198ab14d0b71df9577608f95dcac4f061c8ef8160ac4b154c44254f18ff253c2b0ac75f2c29588e8048d291c9157ceaf987ccac43233c82c561f9c563922ad2d5a527fd587644584b3105244ca9ddd3bb1bed586e259882920a158666fb92e9009a0462b0bc1b92161585643487f90c5e5012855d0ab08da119c71087312131584e3ef8faea9ff2a944418881152240e4a7f56118cd619a2722cc11181e165c2cf960e9b9337346e48e44ac1f1c0c3858898ac1b176c98d560b8116557ab04c8072919581e80d8beeab972234ae58dfaac0b22344039430ac0742e46d153f59c8e1f9c9fa4eff8e6e3bfab00cc1725e557fe0d681ecabfb1cec76355fb87d619e2afcc4b31ce557de08d80c1201157d6445830d28d351a4445502d910e16bc851522798e2319c63b9227191640b2772c3891dca57ce4a487caabe3443c0b984649d8b3d248bf81431d893b5e6fb8ed72bdf4ba49d555bf9106036cadf55a5a196220c5538aaf2b4947a657392d7160647a2762c1731d8936ee442859d1b7557b6297812711053cd66fc926f228548de7ab81a9246e3cd2af5c443048954c63a1873b04953b46768888aa1733a048658aaf2a0e2ba485c9531110957a644084e3243d579e1e987ed0a0d57964419009267e447aaf1c7e10f9545b6394916ca1f342f487c52f595ea4bd2af0c741083a1bd26a9c27304da5022ac0cba72b0148261088e12aafb1cecabe530595722aec98288812072220c9048d52abbf186c3fc95d69eb31c743598f58a2234a5ca289111110d57760948faaabb7047c0238f24abb34e8c8ef9450abaf17f43a08678a96b220c3a08185296a19e27f1c31b1fc557561bd8381112d574e0c391df22fd57461899288ab9f0c3494455cda2920c4c18055cb9f2a06dc82f55c98e520f4c231507787a63eaaaa2cea32a89350e6a19076ab8f394c8f88ebca06b09bc1b39034a07f3abc81f55c590464a5c973531f9116178c98f4e9f9d3e3f9aadec88b0fc21d2cade55c39ee64392782c84124c949b69368f04ab8306dc83055bfa8124022adec88b095e1e747df4e0b8a82382a73ac74f1ce952666d59498ab7720ac7bb4d1b8df6346a8b3c72922cd56e62ee93829e9b222c896905129663d32adbd36d20a144ae9e6912aab6b1ca41e98f34ab6710943785327911a033499355b181ea56c2acad5951bee013476955b187160c026a9c1271bf535666ac8d529d4f064c75355af91161f843a98da09a371bdc75583d11a35354e6a99060ab5b049444b520b911a31cc79f920a9c1b3ddc7558e0cab570a9482f559581f25652ad4c53f2009569e44381932b39569690395a39c96541a68dcd1b1f554dd69ba8c80ab4309bc124559f88421ba2728c7970f32))) (q (q (ReplayFast.packedGroup 6 0x59da6e7c88b0962373c2c1857d25aa4142b55cb01162d41de3f39076ad533eb4af156138c4a584aa88cbbb20225442720c5b71c814ec640193b0a57b50e495e525b9aea35dc92d546b8ff651aab53c88b0e9644b46fe85e128fd5a6eb4d888cad4b030408d9656a273186c89c56a3818e448c08090089d6f0f7c75b5179a2f245bab50c047023e046269bc887019a588c972959d1a6e415ab4fc5591109583e6f6962a9c1f303c60882391c1e583ab4cd699110559c6b388880ad3b50d45f94d919b221a0a767c4230e763b3a6bccd7d1af245ba895c7fb22555a6e25e888d0f3a1d2c8475699867e3922b4bc88107a641328ebd01b23ad567e35a959eacff59fc4465695824615044405693981e08e4608569187d638ac28a932aad1f1d048d2568d82464a8a8c6c41323195a2ea4187caad13520c693513d8c5e44f2b43c4930e66121a829c3eb23c614647245047a08e245c82956858966141a8e3c84d0b6a1fdc8e35683a94e523ab40d60f182159fe3fd94c8acfb123c1e790aaa02f529c80b9330a7634ec444150eb8eca17dc875567b8822396ab3cc7ed09664abab3bc30b250d4bfe05a92fea4a70c2c929567586160ce4180550f9106047ca874eb59d6a58d2b39c30b259a0c02b38c3d32091463624686fd231956a676595a8acdf0f249e3566d8ebe4f2ab35c5ff2c9559a644380cd201549b625e926ca98702d4a614e6b8c6e39aa80ccabb15722c24585934f0b124062989d3131115547644583572952547477e80b91bf5547644581af2a3959769a7965caccf248482651179cee3a04510911714195996446832105ae592ab31c62b1dfd598607681d92465459e30d9166acbf087488d5163a2c6167420b89112b91492644083d32491597680e9331110e381ca538dfaa353222c3a59382a06b062419a90349c9f220472791a8acb71a8c9848888a89b1d042fe91cf0dd23acc21092992c1140b6816944d2145434e3b090d2acb3107c37e86f4abdf022401c95eeacaf220c80488af1e2957f621188532bf94af68ff92bd260956860e695a0acab18d431b941aaca713b42738e1f28a2220a7b0cf61111959463fc8f970f9d42160bb9084ac9f37e42fa9496ac9b039c9fe4fe1911a1fe4a8f54d79106200ca1551a99102139c6d691a8a91f410470391a2a0af51b40618dfaab6f220444584b30fc252ac7ff95b6a8171cf430c945c9dbf079476f4d5f83ca078c6af9114ac833c1cb204d5f8192534291bc1d52b6137860ea8de0abf31fb4afc4eb78d1a3ada7b4c29d1d5d53466fb903720e9476e34691daa45b48b48f189252bb544f6437913ca957222c25987e1226552d63f093d4a16b4ba47c0515b911a1fe475d5633a5ce1ba2af5c75f0ff21f229f0c16128a23ff49f08886abf357e4445563592524f2a7aad10f02e63d52ab3d2f32ace305a9dbc8690d661cdc38e8631088e1c52a38d62b08223aca886c62d221959064458dfb1f2a5902a18c193009e0462691c3eb1a4619e2950c88306624a82b15d62b0ccd37a606f9252a30f3a048c352aba55637a444053d9a7b22154446522788821cec7ae50b99b6e44b279ad10f0b26058a718ce31157243bc97b8a931522235c55d4d1b9a362202814d0291111347668e8f34a7eb186c9fa50f9a1f22212895c86f22555656aca88829c1b38344445131a262222a8fac69f23e939c673890b8abdf342caf756039ce2580a8bed17d1101565e6b89596aa4723b4a9155478d3e551ab18cd732c6153c66b494f0ac37586c4454f5b9eb62232aedd5db110557deafb8882ac1b1d3cb065599839e56628e1d1c311155506aa08888a61b4c344444e919d22222276dcedb244d4ca66be9328a1a71a84869563f853204f497556178396585a8f2c6ad23c94bbe41292eea4730a5c91c51a3a346303a903d20727fd345e09c94ee9a270e0c0ea95649a2b345468993049a33346468b93049f9b139c7e64d879106036c9515577892255da739c1db03c2477c0ed91e126a2519a6a0c7e709ce3d02693c7532c25353e6a78d271a81455e445874d1052455ab1dd41b1109484e4299212a30f461ca7f546da012588ca364f4d8fc23d32b23c80326293c7678e855b11093c7678e86b70d7239b48a58df8ac97223482f88cd20b555d61c595749e3b3c742ac8884ac4b0a1c8b55649a06e45aa78ec6b91e3a1adc6fc9649110237fc7e556498d6e1ae478e8df919221aec35986a3111259240ef927f1f8a589444388852c96222c3a987df2c8e452c44588291106061407a838b25b24f4cb22963b091a123c8ab888cac8f324435d86b30d462224b2481df24fe220c07a9625110e2214b25888b10521f7c3a986b70d723c746fc83c91f8a0614b238c910f6e1efc44180f50d66589444388852c92592c73986b70d723c746fc8d870f761aec351888903be49fc7e28185067258fc41494311c56402409190512266370ca38910f25b151c67d28df907923f1479c846d0c7a1044a385431910603d435988850d76077c0c2962f0716251496c93d32c7650c49db9634ac8f4144b23848d0822396c88792d8ac8b15b42b58e5aac970e2c0ef88832c960a2c8b5563b910603d419c81df25460414b1d5635905225144469431257258d4b224f1d8d66589444396492c7e1aec3518889128a380c64881df24fe220c0c280f52c5e) (ReplayFast.packedGroup 6 0x36485955979ada565a86fc26721bd567e39d959ea38f219c8e34edf81263b7a869c62321a553c66b594f0ac6335bcb184e758d4239d2b64cd772d91412632d8659209138361e8865b0cae3832952c619254953466d684ad0a0d4ffe9ff8aa71c62220c2a9855915ea534458f8e4d2a125bcc8d095a50b3a39dc5108f6d01ee036c76c856715ba2c2c57596aa9edb01fc71885532de62bd4443929f15ba05cc5758a9116024bdc58b9575955e3454a8350d59c3a37da9d7c4ed1c3e594c7bd9627241e086c9d753ffa7fe154c44356c3a1ae5b0a9ffd3ff21aa288473b8f712aea3db42718803245155d6aba9206a7ff156486a8a211cee432c87793ff15da547458f8e4d2a122b748f456c782e65b1a903cb1f219643bc54892072a3a2bb4726950915ba47a27b6c76d21aa288473b875f0ea622344458f6d0ab23dc458f90cb21de3ba4aba81d525e253fcb6296ec9edb43545108e77219643bc9ff8f6d2a3a4364a848559163d5bb6b76951d26dd3db65108e77219643bc9ff8aed15ba47a286ad0d51ee20e2c7b690d529363dc46f086bb04c25bc43a181d52df21db43af87530f7a200c446888b23f24bc495480e901fa03ec5488e9725ee2224b62882b1dde4c342c895e923654aa603f93cea5e303d49294f6dadf24354942876928355be686a96f91eda4bc495485591dde5b6403f80f5031a47640b2910f24915b66b6290d525521564b6c8b1f1eda4bc403f92f7152205cc07492031ef63934a84958728713bbeb6c8b1f2a3a2bb4726950915ba47a2954d0d51eda4bc4b7c88290d660e1446a838f00fe39f42ac9297110e061c954816b221e49227b6d0d51ee20e2c7b68de104c25bc413896f921aa01fc7778add222d3bbe0ea838b0fda12cc77788891cae086c96d93cea6df54247264f6d9eda5be686a888b15ba5be49b7886921aa200c98b536fa9363dc4401911709c648a288bc1d521a22c7cb6c8aeb21ae3934a84943923d255d454892f7240e5b14a1d80f5222e04dca2a8f8d26dd5b0eb618e4ca5e3139cb7b56f99dd24352805c8870436087c4468e972282477c065900aadef1f9cb7b522990d64c52b7bc8690c4a1f2a86aca9325ee43bc2ac8b1f21aa061cb7b93ff0ab22c7c54992f721de22040b9807f2452154c57a94d11c9a5424b7c92dd21de2b745758b01162e4064a838aaf154a4bc4a2791df1c0a5bd42ae8e46adeb5bd42ae8e6cadf33b845528aaf2a0e406458b8b0115ba2baa86ad0d51c9a5424a1c8add15d53f0e4018fc2adef156458f8a9325ee43bca8e8aed1c9a542456e91e8adeb0e44401902eade72bb496b56f183aa3e7a80bc633202d4ec69d88882addf39dc86556ed95da2ba4809501787ca3df26f4c2911bd150e64438af3203a5aaa68ad34f1a2a50e480b56eb8af24632a68d0cf21ae2b74575551da19e2bb486b5203a19e435cac3cadd15d543565798887219e435486b901d15be2baab33d66711014fee3fc93faa167032485955f18e520f24af850bda17a561a7adcbbb17864c2aa17d42f110136a637e8da92a494c4625f9310a88b419ca22938ca5eb18b498d54ed9b1653b2a54cf952952456a8dacd91236950ae4418807285639546fe5587ab0e4bd2b05c3872c1541d671590749ec33d847ad92032a3945268a494d09b5736ac89656e9a12605b2927c06700de087c09b937e9c670dac719541fa83e493ab67c883030a04e407a96ceac43220c19f80cd2dc6064c0279620ab2f35cc78b9596a57b0f447d5539f911620a43a691571bfa24c49cf4d919b2219e2ad5d5ab20f93e8644284151f414c966408c830f5a4c9455c8abb1a2a4af493e88810a765b9e8fd8882a32b520c8ca56e59d4645b272bcd0d1a0e3a5c72b56e39106013c19f930eadc33d5c0d494bcadbf52f4a414e4391121a8c7214e5f9a7a397c84c56dd911a06e4a0c504f8e76390276bcdf700763b5aa3ec85328f9599eb33904eadb708ec11b9408adb343bc71892f721962a949788a90adaf07541c18300adab073c07a9674ada7223406282dd1c7d5b468ef94671bed499e933846aa72750ac48c9392ad9f220c443888d06624032b66d10f0b22059ab65ce87071e521ab64cd7f28794cae441804f26553e8e0ef8fa2a213477c8844d3bac42392269fcd3f1a7641c27c4c8891f124b328aec7691c8e1dac8ae4f899eae3e2274fd3d910963a7aa4dc261039a526a770c0db1dc15b1e0748f7aad8b220c55290392d695b0e8f49508ad4b220c06d96a49e8b1f7c2ed8f44ac1b188cb0656c189261cd424456bfa5d25142af0c6fd2bc1355e3989198a30f461c85d4daf9b5e44b289dc88b0e52179489d958f230237f28a6c4f110d24532a5ed4bd111550ce2fe880728654036441888d201a3b346ab8d36ad035a0460753238bfa4c8ab5ec88d036e0b6cb2556bb95ea2bf286fc17506ee0c7ca2550dda1ba437c9b18bc6ac1317f4b044e8b9d023a2ab4cc0cd2d31508630d9420ad73186c8d9530f9106033498756b7911617843cd9046aa2b54546d153578d3e4d5ab5acaaf2a0d411e823888aad671a8c8e9503f870a58bc111903ea5ff0a1497f506f80d241bab58c13925693e1e6df8dcd1f0d5abe140938aad5b03a404a93cf1109424e0c08189112d504ea09888aaaff098cabf508f911a423c4a49092a7930f4c9e45677839e)) (q (ReplayFast.packedGroup 6 0x222c41c94b3225a44d27dcc5e31f714d8e86e93631fe953865848b0b2d921624a7050ff9776404487f5725808a3e2ab91cbbb2ae63db2b90c67f212242246e19642a7170e1c9c5571f97622f0c985571da02243fa860d0c12ac15b2658596c916113876150829f1c393db68089568ab47568c7404ff3974e55847f98ff4a87b50f47b654fda9fa37f2b8dc36106995c661f591e30a3234eaa3bd051287a51dc9b653c5a78a384ab8bc585095a3eda9c5c28127155c5641586a30db15c4e1f58e2b0a2a41aab88cf091aa95c3e38e8d56ad2b5a546fe539795ea4e5a6dcc88d0bfa1fe48488dc31cb13bb67448e4b29f552b62568eaa9a874e6c7db4f4d91161d2c7a6517390524142b12c1df070658926facdf522e5345657e8d14ae0f222c4448357063a06c412c90732e0e07346a18e93295a00f40f64eb5911a3ad47768db91e2d5c366408c8326ea1eac730500183be40029c5c21d06ae4e2a688cd111a1e4b14ab1570baa023fd2b84c7250d121982addc8890d4656eab20cd3d2c8144a60e99128addb5bb4820570783620d5c69e529daae64a7286acc0f047e304268ad4731a2a3552b81caf52e06221a6c5cbaf2b0d35ee95f8e88a72f53ec9cb56ed8a7e5a026d5cdab2dd936366c68d7a9b1f363c6c5904cabeb033419f8d3aac93077cb245587ade6561a875c4ad285d5c0e56e91971aaa3454a395671910212ccb3855e78966579aa34c28f28d14e7e25890949af7362c2365073911206c41ab9072a13322240d88357213135de6bb8d7b1afe4e7a92fc61724bd5c163599700a2331fa41868faeab37221c0c9959aaddf5bbc856caa51106288450692bf1d0a42b2b5dc88515ba154c57396baa9cf2c2c2b388849e470a1c1488f2311154e0610e825927014bce9798c64a53b55a494e94e6a72f2bf46aa56678d3e3dda7c3c36506be225a92ac1b103d93a9e7538886ab7756ec44451e591021f9ca305675850e59d2b7ec387217135c688a8d249ec317dc30b8f610ff253aa85ac5f70d6e484a7b0cf61216a35c444596fd110a1a1c34691e511120d5c10e86170eca17dc1c192552d5e04e435b88470e82565c8e7863f0c8237f42568f872cce4e5c82652558aa6221a909c74124253d864428d710c2e17dc3fc94eb2dfa3d841c1888b050e037c3fc8e0524aa4794444821d1f7644649d197052e053d862a98886a16b4794444821d0c2e35c444582872dfa17dc1c18d6d1ae6220406f87f929d6495485a88811ada35cc78b8f60a16b42d4440888b23ca22241ab821d050e38148758d6d1ae63c5a875d0eb2bea435285acf172e071a1c346888b23ca22241ab86170eca17dc702909721d618f43209067110a5c0c78684111bfa1e9c737834d27b20b0484857039cde3cd27b0c88b23ca22241ab82871c0a43acafa93a2a4ab1fe47028d0903ca4e8c445828707060c3469291e5111217dc68380df0eca381492a8f61110e5c0c85a57059ada35cc78b57038ab22212b80c71d25494a66a588d152a7535c66b88d732532497ab7fcffd0b5e0582b7ecd71110635cca9a505b911a4184479905aa7f321943fb93f8a82b4afc85d540d9bee3a5ca06525f8bb6497a7e3c7291f8d42b651090ad28295bee64087ab19055bd618996d6a62f562c9b194e2a22f021c7f854399d025b1454956ef954a5bbaac3d56929ce4d8e9b18bc2a407223414296bca3b3578c44556d9910a222420b882b079254baaf4c3c928813bbe1e68f0ca553077c19c95b09d4b220c2d884e31d495be6887859102c55bc67fe85b102c15056a7d92831d1153961c28287060134a644180f5254634a4a0b4e35a16e12cc44583571c6959c644087ed2ce152fe3c294be9d033a04a8394e5282a3a2aa4dc4232b4942e604a818d02c134ee69d88829aab2b7444294731b46407457a94f89ab7356c6aa9060addb4f64b7690b90dd536ae6d596eda7b20da484854cf87a2533aa7fc38b1e594bc6a58930529f1547691f8df6a5e74bcca478c14a40f288490353cb9e2e4f2a903d2bf1d0937ae78b9634a9ab53e472590baa96f2234197964aa39b1fb48e6532b910606349954dd19ba222626b4cd69296e53526f3cde71bd6198a819d0331b5948a687c92d69edb38847db55a58e82501a924c59d24914bf674594f89b77221420b88391b7552b6a568d4325f95106a2088889cef39dca8394e5282a55b2b77d6ef155e5394b628a932ad95226a448888ad870f2c7d656e79d1253ec54990392dce2a42a44c5e5107252248b450d1a1a25b0a9b7d0c321f2435c96b936ea2f318a48bc5669acd22232711d6ef1c45539e5ed94e69feb2f6c7fa54e397b6538a86ecbd91fe94f769ee90dcade74f745e453dba7b64372747cb151d1d368e58a8da29c6338c45754e4d9c622bb2867ce31219d43be8778aeaa1f343bc57650c3a1de433a955d2ab218542ee95590ba9d134aac5744e819d023a22865ce81219539de73b8e889adf220c6b58d731ade1fec76456a3ad46220a814c25d205153466bd94d0a01b40344434d379a6e220a6afc0df1abd415e82b8882ada34d44b6851099a0e44228a6c76b229959d60e79674a4a709fc9294d23809a348ab27d4b72c9d39c673890f8a6231d9c98852f58ec24bd2b67d6cf110d4e4e9c98882ad5b0e2cb56565b8d66596aafcd5f9111557be0e895eea167) (ReplayFast.packedGroup 6 0x5bfc0c686b324d957ce07a80f72be54e16a0f888910d2582a936c88708461cecafe926f110e214c93690a2a9370e1ca4d52e58b5616ec44c549ba9361cec446941f0ab24a5c972869f270a221c0c296dd2eb24ce4762959d25d23d2444084251c0242a4b6691c1252e507c9c28887030a2234ace842525ca526c39d833f05023b342ff8819280d4706445883923821f849458819111620e4a0391ef0bfe56dc3b69418a5174a2c44553858ab24a5c9c29339031a3ff4972949b0aa2108c39d808b2a2642a4440909b1096156494b808b215205dc9c2951311024ce40c1818f031a06147fe842329364b9434f873b283e223419f902d280e55f471585ff0dfe416c16c82d72afe4d1c8ce826b25a238447f586250fce1c648c791c51b0636ca84dc88b107212cc3f0909b25171d549454e1791021f9c68d885f1c2d4e16972949b252e03dc06d88d311024e14972949b0d3e1ceca0f888d067e0a047c38ecd0bfe48527c3c84b1f0d4e1644587e11102222c259869f0ab2022c85496cd270a3e84425957d1d9e410a7c3c0ef01e63abc2ac9297011642a40b8817711a6036c44096cd25ca108ca4d873b280e17fc34f8ecf2afa47bc07b8551283e223419f86250fce5cec7c3917b1d5612b47aa854f20960f2c6fc8ecb1b7e376c85192790b76217cba64f87911a0a0413081cd04a209bc135919d20be0d7c7c392a72789426e4408fff11161f8492e8d8321354b964449297111a156404590a9221e05cc4408553110e0614a0e938b25ca222c3f0882923821d4c97d91af22664b4c2308fb6ab5706e4ad556c391024e0cb61934aa93715641c3808b29363e042a98886a9370e1c045941f2cb64a5c2ac88d3111a526cace8425110e03341c3808b215205cc440941f01de03cc757919904c21f9cb058889221e186c07b917b1aae386c3a0833f1e8e49ec408930d1eee5cec91e9058a93715641c3808b215205cca0f80ef01e63abc8cc82612c16222488780f71096596ca4d541f8ab20e1c045941f01b64a5c71c541f8ab2022c1c38741283e53c48ec80f51f02221c211854f1e9547664408559283e1d04a7891d9110e108c2a78f4aa3b31f9c04583870ff250743af9292a83f1564a0f80db070e4a5ca89527b911a0da406681391a661f9c30d8f81283a49e493d91d9214a17fc40b86e8ad53186c8cd96a8a83f22043f3881d111a186c3a08559070e022c2a98887030a04e4699941d2b3a3f4c77391d9084a507c2ff881f102e1ba2a4dd49b0bea220430d917b0fce5d5ca1656a99ffe5aa2806d1e310064032badc5f524dd47663b6828123b15d66077814126713b963f386251dc95d5e7aa83cb21355d5644090050b2e3b2c8254f478df23d1aba9d723237d5d4619295b0acb317f439b9658ae9f404486e52f1a022562a6cecd971b394bce639888d1912322c6408c8323fa31dc17292f2ac032fbc4448f6f2c02303c608936b220608f49789580ae934a34ba4574d9102346c3f59004ae87523cba1573ba3e25ceab9acbff2e6d39ee8738e7b21da5cd2b99d0c52e655d2e8759486a423439c73d972ca85f17f49094e4b9c965ad2ad4ce771c96388a8fbc74123ee3d2ab94d0f52e51346e4408d1b095a56a4a174d6998ca47446b4921121e743148795727a1e246fc86293b329725c9aba4d1bf2e695d1e8638e86ae8b43d49968f3f18e15d0e7b78fef18ca4842ba0cc892e7f31946b4573d97764044870573ba99e37f2ad6cc0f1822468c11f82392b595ce62fa9214a8033fbc8d19400aa232e9ca885737a1d2300c94690d72e6b43c49d990c529725ccea438c8921d55cc6872972fa37e5cb694693b32e5743c4a5c9729a18a5c9e64490f39d0e43ae7f790c6addb220482096ed21d547468e890f29feb474463d532da65a43ca6b4d32d18f553466048c1aa1d3301c87450d7980e306a861d0c321ad433e86790d6a18b32ec86250c999764322863ccbb218d449e893888cac8359044445361a6c2220a78ad6571e293c8e3b68f22a97f4f64a5f50639a0e418ab6cc8ff2db1445e68691169aff35fca68504d8c5641326bdce771af55c5eb8b8884ae075c0c44255e78b3a579ab4cd6991105591e2739646abeb57d444154cfa99e22027e3cfc7111135ae6b58d68a2130234884567784fe59da842c379210944a610d9128a5573a249555311a6222232af7cd072bdd4a7694e97229d133a04744540da81a37ea83bd077110146ce10f9220a81b4b14a06523784fe0cc491b531d8ff24a4a8bdc7e722f536466c8931d1bf9541e401948c9c47388ca83526ba30249aab6ec88d052e5b7292ac31d24a95bb6820853d2dd93bb65d38eeca3b7476c8d9539f8d1a4e7a89ac7410d01410e9b69042a09b1cdc2fa8684aa232ebca888bf2a32722041e891929d53221c0668ea8abf743f45fa4f15a6323c548f195faab3f211cacf4d9d9b3a41326adc135050a52ba696c2832282477c74f552b839a54aaa34d4691115449e4438369019a449cace900d1a6e44846968d5aa1fb2a9ca96953b16122c2cb6490fd0b1250dab86d2ad2e1a49a2904c317241134567d28e5aa73f222c896939f1d654216184835b04d2421291bc30b246d38c686790d715ba38c2ab5cba717764044ab54eed975e5442769c3eb07d23b4a742d53b2e3d568e8658aaf2b463a147768d14a967))))) (q (q (q (ReplayFast.packedGroup 6 0x12b4765941b2dda50b2888d1111102405cb188f169f974bdc56e90eea22321a4444825d111a5a0ca5a888b05060a142ac808b072222042a9855d0ab6204c888888701e64ba474b8e65049610943a186e90bea3f2a722d28d1c8a5c9aa5ac86911021564b41839110524a5c409881b0116444407780f301ee4b1ca5a87e10966443c8d791b1221a4ac4a0d51b18fc212cc045876d1112097474b91b11a9e3874034906f270641442128f571b9a54946ec9070ad07156444096831ac6222ca8987530fc220a425990512b5e39f42a988870116432494b855d25b24444a4e8ee30f06517c6eb8d8528353b8e7ef8ee31baa3ffa864d6830ab2022c1c891109cfb358c4458829110212ccad78e7d1bae43243f087532d0615642a98887252e1574a0d92d9293a36167ff91ab1b0a49727fbcfff1fa539f68648d6311162204b4195130ea64a5ca2f93d90ab220a473e8887030a2234066955920aa156c2ae949d267d43262ac83912d06022c888520b98ca322490590c91fee431cb6556f79102167483b4fdf87160e44a0251ffa49e37ea68ccbff1a3247fc7ef948f2ded38664228e18ae6f2eec5ff97369ac7358c44095132b22211cae3945f0d721adc7ff87f92629571eb4185590722022c8885743a1ea5ca48628c8119063a1c1759743218d348e04591151fe2475469195c72369484e2fe90b5242647dc98494f0a67f3e5ca0291e310064cfca364f4195224bdc8618ba71cfe40445dd90e11ee643949468887110232447b89729154e52e4aba93b32a1255ac8df559191025a0cac8855901165a0c1c89110ab2356442ac808b1e820e2c8884e2f8d721adc815d4832529586619f80cd030a22043f3808b2c3247846fb93ab247e40ac273852f1c5d3d060c2888d019a1f9c30d95131fa6501427784eb1e2e517c9ec884b1e8156462a98886a0bb04d4a2854a9ac4652a482e4f41a3c6200cb1192972cd14af643486b328bd5bdeab496f6addb0f0c7d556818d6621a43af9634ae6f2ebcb918bc32e6e2fcc8089500adef4394ba45683ad06220407a80f71ac65bda722c8811c8a5a04b76854325795d2e862974aa55f431ca4356838c3622043f380f72d06222c25992aead0722043f396830722358c93c5683ad06154c44087e701ee03d47a087f91ee22a9c87190112b22459c630901b23c638c4338918f0796506a718cba70ab22c7c7188e7f11022a4497b888701162b7487795752a124f6c4468f3f18e62ffc61080f51922544c5dd948b2b164394946972929724ecc8df956b21ba2fb477692972152460c73bca211cee55b4b8156839112097407780f31d2e564444087e701ee03d47a0808b0ff22234b4191990cee19c4921839125d249e4700876b1c8e0f4c8ca845922855a0e44087e72d060e446b19278ad0715640459683252e42a26b1d15d11015a0e5dd88810fce156407b80f52a263d043fc888d1e7e31cc7b88aa720222fbc4449591174e478c5ff8c2119222a4497b8b1f15ba43bc8618e7f21c23dcc2a9888715ea55d48c19509144255ac73b956d21d25c0c7768bf3180653449d98e252e525464b008f6f2d925a0a8c1c17102ee03cc04580ef1fe23a5c8c1888d1ac609cc910919d25d23534b25559191021f9c07b95912092222a90bd3d9242d3ae644086f70df63ae468d5591ab2222043f3929d072249e48aec55d22b94a762ac808b252e42a2824c88109664abaac8c8810fce03dc07a8f4101e603bc0af81592b22412463087f92b2205c40af8177221e22342a9888715ba09848f1808b0ffe4a74ad081cd28ea3f64124529d8e82156458f888115224bdca898553110e43bc07a8f71154e55d4a84888d019a3cfc63986a3203620ac13093ff17fe022c61087e7192203cc46980ef01ee2eecb9e929d1102438c07980ef258a38042ad8fcaa53b3fc41248bed261a3dcc872928d2e5252e49d991bf253a5ad48f894cf2b7638348c487270e42509c7d54fd9a33a07e4b255427907e347ab5acaa725ee2ae482c96b5014e509c9cb50fbacba43ea824c6a31056443c44087e71e82022c25987530bca36949ea90491fb247348c588611be25d549b68f8f2772378c74b91831fe238843a192c52b664dfaac8ca9125ee156456e90ef02b205c40af8177221e0984a8993ff23c62ffc0458c2111021f9c07a8c9101e6234c07780f7163e22245f78e9723063fc4ac891990e864b140f38bbb20de01a45e78f710ff21fd42128f4321c22a9c4468c731a7235747b98f3f1a6609cc8ce8ed92ce258a2699ca211cee55b48f48ae72a1234cc630941f019a58b49829711253a43a4946972929724ecc8df90d71822300c38187070e1a1c2c5f9973b2cba5c7c82c94b107d653e47948af525de4b92a0fc553110d34ce440925d24be0f2ca0d56598d3e214cb2c53f98b761cfc9fc5385a55651ca725ce4b1d01526e6488feeaa271564a89818502720e1c99c80db0ab2526c9c29513030a04e469980f7283e220477287e70c4a57cc432869f01165b344238e171f35507e2ac80f301de544c09c941f070e022c7579199013e42a2a89d49b110e44049c2c559270a036c94b83872a2555d657a92292aea5aaa9c2d3851102156409c8d33283e2224b059615293557f635895fca70b0e1c045855929364e14a0f88892c16189444087e72be6221c2a792972672) (q (ReplayFast.packedGroup 6 0x454a85ac88d0ebe42d481391f6a2a70f7c8a94f439e2e5132a95ce972a554aae5488a0d257e4aaca399555163e42ec2af8af49ccb221c066818506d25562b0bc09927463abcb0b55ed818657b282bc1df07163dd2b28c39110d25942919c0db039a013404c9232a97f096ca2555edabda416299cc38526714dee138952aa6730a1cb6a502ba1de430a76dc2071db558660ef9513812a09c47ba511197de52d2691c41d1eb9475e9b190e92e5a5a0c8eb91be9a6b11f47638fc4a93b09ac124503f81f603f481f527fa5ba5512a1dd0d328754e0604a9380a0ef139c2cd852920ed461e50691869fd328347f44edb807a49527f4ca211fd1481e5069206ae5f55a4b97529bab164c5c80f929aa82b4b748f38df8a50753e49419414a30f288495f9186aea73084ab1972d17da5d4a885d10b1cf5441eb8f8bf2a727220c40184e727254e3e6fe963d083a110c9c78f28a56731947fa93ab218a3a1c95990c6a417222c6308f3f241556d62f287ed2b6950565069414a20746fc9d98e252206441c6018f6f1db53fa695f8fe89db7319c7fa91d11e7e3c7c62f8c7327563b6a879cf6f21e6546462f93792e5143ce6328ff527564bcc87954b597e65a0a6cdcd9b08d94bce6448f1f25e55cce40187530c5e21a478cc7e11e3147468e89732ae3b2eecb8e53aba65a43d478f8c72a613123472d4f9f84da3e7a9bccf3f26f15cde630888b111a31cc79f97369aa3075474652a597de5a0c5f990112a014fd635993350e3a21a49fa844525495946610972c9ad3439c7b7928d1ad15cde5f79736ad072ffc8748c0329a25cb2a1cd0cb28714b5e72692d6a94b5294b41543b9cda40c2875cc77290e322c8755725823e0634b9252138fce1f2ca2f84eb1c5d34961c58d24ad67157496e8e46ae5731cc446888b18c23cfcb9551db8e82476ab41c5592d065acc9098553110e1db441588470d4652ec94b808b1102594ca1d855b0aba1f9cb2852138c36484cb5996830eda22042ac87f9280a0be42a98887252e50ea909c8892d0615641c888690116097490991991aa2087c97493092d7e3dec82e91df23c202749d5530990d20e44444888701164c24a1796b2a4275acc2fe88470ab2484c0c287f910d2022c1c888892d0622043f394b501ea0bec17887c524fe52747bd905d044234d48878d22a96b22043f396b32426061404583912d061db49e9931ca4275acc434808b11120e44443854f24255aceb59855d0ab63e5ab59d6b3110252d444587e12d061db4888855924f2223406681852a2620a425990512c320cfc94b85530aba40ac99c8d6d0d6e0be49bd945f2b8a474cb119559297e06dc82b502b8eda4a5c2ae933905f246aab59c553110d52d64469619067e4444b41876d110209fc47894b51056154c44380cd2d6641842ff855b0aba479c8154e3384de0e0471954b58c365864a5a888d019a0614444968305060a1413f833f22221db444094050ce619d4401923f2282477c74b8e0100d2493c7328f43084a3bdc11e87e7252a49e435b946d2c6552d62a98886ac33586441594b522225a0c3b688812706586441594b52d061db4888888d2d660334440827f11e21f9c30d927720c217fc2ae91e725294e0e44593830bba156c2ae8f972335586644096830eda444430d94b52c3222043f396830eda4444446827f1fa613bc27591351dd6502a89ac881226a1f9c88896830eda223413f8fd309d613bc6488f3f17de2eec8088ba70ab22c7c54892f70c3649e4a5a818515ba43bc8618e7f21c23dcc93b80cd2c8e4024b118aa718e6544c6108bff0aa63c5caba945f2a124f64ab590e9252e157482a96a91a8a31848d19748ac33222cafc85db2337156494b855d293a46aa978d57325e144d62ac8881226a222ca5a91112d061db494b855d0ab652747cb91ab0d6e466a89ac881111a5a0c13f91110eda156c2ae8f97280a52d406681850fce4a5471792790bea414c84b8643226952d62a98886a2232234b41876d110215641c8886110ba022c88894b52c32459c2ac9619030a21a40458391111a0334a5a882b22220cfcb41876d11020984af781cd2b424664a3a82490d4635443a1855323be4b1cb5f96cd22be594c0bb8e011a623f9c9ec82bb06c647bc95388971c2604acb7b4e139c260c547e55167a2ce1f9c445827f050a0a0c2a9965b019a06144408f71247e57648ef874101ee5b349498d1b0ce61bcc90b86f09f97222c9c185dd2b6d58662a98886a96b44442ac886901160e44446888904ba466410d821f25d252d482e9618a96b154c4435111a22215645489513072221a44469683296a222c1418fcb1e7e09fc630808b184221744308c730eda220458f8bff0aa6406c4438185252e15742ad881327a65b34b5f8f971fae3d0444087e72a264ffcb41876d0ab244442a98887030a21a4045839127a62234a5a888b04fe22042ae855b1f2e3f5c14192972d7e5b34409901b17fe2a447e58c911e7e3184610885d10c231cc97b8b1f0f9e200c55395752a125cf4baa8bed1ee64394946972929724ecc8df97231cee4444a5a8391111a5a0c445827f1102154c443876d0aba156c7cb818501164f4c430885d10263f5c35190e31d72506ca9283e508f6450a7a0cf410fce5d545f65391ae2e4e42baac6a31102087c73284252a4a5694baa90050bea) (ReplayFast.packedGroup 6 0x5b9c57e94d51b463bb45dd8ba717e62fd45f795b521f9505e10e8099012e3d4c44180f5030a0e1c19892a1282e34a49118d4b1cba0d540298e691c52041407f8de9227e4d0ab21c88322ee58944428e430c3606141c392f927162234b1f95eb283a03dc2218169221e590cb4752f9830a222420b87290d4620ac8b18e9b11023e9497c92b49c87186c4418185070e222c9fd87df0ea6369474a888d24f2507404c80972242154c8065093879e454aa65c8812c62532a8bbc8850aa6221a7e3c889082e3f1a784cadd1e115c9606d9724a7f7186c9fd56e58bca20e425584b12dca37f2b12d6250ab22212b12d625110a45dc8b18880a2ef45dcb12888510561a8c8498729082e0e1c7ac8e43061a0a1c07481df29ca4594a778da11f1240d4114971a9c8715741c384171c86434ca1d941b110610f4b374e43870e1a8c394888d2716390c74892390bb253442ae92dd10065432a68c88301b65342b37d5f1256945deb1288850d46157444585e50ea61f7cb6f8729111620e42f287df22ee59bc8b6926aa827222c2f288390e52105c3ef874b21a65adca0991c309564d141e783c92dca45ba849c8850aa6221a751c5df2e2946067b88a929b4303a418692cd29c9548e07195229b27179441c8729082e1f7c6c9966f1b4246042558eab29061b649e383c91d45364e1e78d9324cd3b261c188971b3e3b2281ac0e9206a077c10e83832006424cb5488971b3e090ca255093a006091c12d90932a2e225ab12d62524ea57bc0ef8889043a0e0c4428559260e49d4af796251a8a2222983c88b271622342ae8f5920064c1c440963127ad4c1e1c180e929de4c1ab54c1df043a0e0c80196a9277d3516442855924920e0c07494ef0fbe40d496e81df043a15747ac90031a8a4c1ca5f888d0ff64efc14e829b1df65aa49d187432de24fdc7a29156a7ef211c20e93f728354efe074903503be08741c1971b1b3e459444b8ec984b6512e0ba944aa97f0a44944971b1b3d4c1e074903503be08741c18dc7050e4c1c1b0889702ea52fa6a2c38301d253bc81a821d2372025c04c8f532e3635127a2c3cf07ba3d1476456259eb257bc0ef8889043a0e0c80195ef070649d44418889043a22142ae9625111620a481a969f23724adc04b8099221e3d4c954971b277e2204b619678ae370d44b8d56258706220c19c821d110a371c143962506ce0d8444096312906061407a92a9243a5a7c95b8d471a960facb2b8f7d018e37e4702957aa233110c21f91b8a4eb22142a98886aa8722047ff9678a4934924440563f8c36515ab38c88107a61674b388f451ffd53467dd957aabdf2224af7888b06ae22141c392ef29a2220cb1f938b111a211c3af90310ff613dc27384f109ea220478b855d2a8639b4a4190bf1c0a565c2fc927522323d5c329863f0c9e4c8484494691b8653a42878509274641e479a8ed8ac7f58fc4424ed99bfa1044786563f8aa6221aa68d4d1070e222410e95ef11160d5c442963f1db2036c7938f85271606147c08fbb256a223404b80992af605d47ac88470ebe40c48f0911d270e06a4817900306ce0d8483391b723c6225c84795be9f0b22142a988869db322042ce8ed9216e1f9c7c293d12c62157479c968b2e1e1db43af888d24863cac9d1563fa9a20e1c444821d2bde222c1ab888501ee15747ac963f271650740c2888d0886025c04c92e1108e1d7c9c3910f22460e1ca0e8097043a222c04c911d06c20d9c9c380f7030a4b849c58357295e3c9c0ba957b23c238140d490031cda419c8db9409112e423cb2b5123910258c41e984e70fce3ffc71794831c0a565c93a957b1eae448c06390ab216e595c7d285412d2d58fe44385531109423e1738e2b211d5a2e44096310fce5a2aaf7c7530fbe3f4c3a994d111122214af7963f1106459c446855d258e534444295ef2c7e220c07b8f590aba0614970910f1112459c4468387283a110c41487530fbe5a9c44180f7030a4b840ba83871e4e507404c8097111208747dd9387223a534cabd91e106ce449480181fb26c15a9e6bb96b71f4a396c20896a724d2568431186290c7244c2963c8812c6238bcb068ffeab4322343ef9456ac7f13c42ae9688a2cf4e2c1c3821d10521d4c3ef80f7283a061419f80970132459c9708e332242443c2ae8f5924465a241aa8351254658fc44096c3ad86176c7ff563f843a502407f90032c7e4782af7c8850aa6221a8b3ce03297a4e8c7ab9238a167490c85993a2acf359e444054d18ab22212ab3d1052acd554eaa994d0ae932ffc874506ba0d6220a7e3c8890d463f1aadad5b5152559be39487550eae37e4a41966ea0d7047c023906a9a8b077c8018d9f20013bee14d829d05f64e8c77d56a985360a749d19056aaeb15248a95009a6fa3c6aa5fc309297d40fe0ef903ea817088c11292e92df948366fc8f9724193bae3f3931ca26b1d0c13891b4a9d33e943d194e8a42f3bdc90b8f90ae5f2834510920729a9409e6dc90271f2e36427bfcc6111163dfca1b972ea9d353a47d2551da4865472b9cc7410d6e5ce28cdd5872e61584678b9632a3cf1f9c30d9405252a479c2ec9610a7071104b824d6998c235a44454def911a21243af861b0ff21d042fe8ebb1b72108c8138eb30d0a0f941ef8f171bfa37bc37a5633a39e3dac75983df0d0947de0919153891e))) (q (q (ReplayFast.packedGroup 6 0x2c7c5d38a0d21962a9c72590f9218639fc2a992292a124f6c8ba8bef1ee64b8456e91fb1922308462f96e3019a4a8c5109207020e4afcb018a93175e362c85e943517e6425473d963f18e53736b1f888caa2355ac92f93fb252a22346398a93019a3a2cb119095272e468ca888e7aa12b3204a1f82bb2ab1536e2a98886a2771db489d927322ee222ca6d8e270aba2c7c5d38a0d219644ec3b68829096242546e68abb257e288471190f9218639fc6bb8c73111a47f46108c5f11062a9c903960329f62ebc809950927b65bcc98b9179192243048e5833f17de3bb4a5a5273911620a43ef92dd24e6506aa5acd8b2969430658f8ba7141a432c8bb888b105212c484a8dcd1576389c95f8a211c4643e48618e7f154e481ca7d90132a124f6c4419603175e5bcc98b8d7718e622348fe96c91842317c64891cb2c1e2fbc95a8d871b162b7408396830aa62a4c5f98af5218145e69f191b8ac07388ca7d8b1f1aaa580c7848a90a9b7154c44351f7882e57c4a0d4f09a3f63c22b98cd8b2e61581e7b796072acd44ee3b6888b22760bbc17d91f71c4e55e4a6d888b23ee157489d82fb05de1db48bc92dd22d24f8c4468ded0d6e506a8b4c76d111644ec8fb8e2705de0bec8bc82fd22d2415c79a96f11b625094488845324be5892a6dc61b0e82536c44192b723724464b1b910f111a59ec8d24f518c46506a6d8c88b1c4e36c420e8f50a2f345dc4458e270aba55e495f8a21184220a462f8b1f174e28348658883154e4adc8dc81852b5247ec88c9637240e443cb5290f91b262b744468c712dce4c24a478bef23d24344b888f1f17fe54245d78d8b27b65bcc98b9749237e5cb478e96352c1a1f148bc941aa3ef154c4435579911620a4440960f0b3a52ac205843b2af144ee8bb888b2276389c2ae91f725ba154c57a876d2c1e4afc5108c910fbe308462f8b1f174e2834865969d0e525b7c5f78e2d28f6218463995a1154a50e4856920725ae4dbc57e95152a122ebc6c593db2de64c5c89b888b08ae2444229925f2c4944de89b8d7523d63e9c2d6970d2d062fccab091812a7544de4458829226e123420e87411eb95a7630d9177111644ec713855d23ee4b74a3d8c731842317c3b6917517de2c7c50690cb0aa651c4a1c936f174e2a9496b950927b63dcc903960f15ea42b457e95151b165d249468baf257e28846488db11aea41049e48a9317fe46fc9d9972d21e64c94b4e8c02ab1b186ca6d54258aba5b7cb07916911161f7c414917f2e1e3ff410d821f1f4e4d4489b8f35261156864458829030a4ad48bf910f08864c2489b8fa70a22145c3e7569daa765a72a3dcded28f613c478b4db191161f7c6d85471ac1e222c4148185256a45fc88784432b1d47de8bb876d111644ec713855d2c1e4afc5108c910fbe30844148c5f163e2e9c50690cb11062a9c0c28e4b21f2430c73f92072dce404c8fd80db256a45fca84910f15ba110c9ed97111b26563c5d78bef11fe5b7cb7993171b1647dc58f8a0d2196220c5538e4b21f2222c89d8e27257e288490396e7202654243b6855315ea58aa8fbceed0e8259ec5f991a50cc6223463985e12d063e946408e5b0572104495191f7226d389ea5193eb1c3e59e2b15c883141a432c5538e4b030a222c3ef917710522c7c5109207257e1574b73960f15fa47ec06d92b522fe5a946aa910f15ba110cac796df2c56157444588292b1e5b7c47f8c21174e28348658883154e392c87c90c31cfe4f6c5d796f3262e389c6c98bef2ad25d24a47960f257e32442478e5b28e2176c31e8bff2b42509406696992cae0facac655a197de220c8fd8aa71922222c5d392952b4215a45498b0b2a7654b4a1a9312a8e3222c3ef9470ac574c2489b531397ea440aac7c88b0fbe4564ac793131bfa520c2559132a277154c44356df91161f7c31c96dea84b222c3ef8829174e2234a1296b7237e44ecb15542598be222c4468c711e3e59428b4c88b105222248b484170e52509435784ab290657a49e356e58bf2506a8bec8810fce16748be93c8a0eb223470285f9274641d48444dedac1a156c6fc4ed99cda3f0a6eec881111642543f68f4ea2ef20748bb4de79bce37747c8560f9102222cafc85db2a853a8e20b8eab1d454c262089308a26f222c89b8dfd0bc2583a9e4c3d30b3a4f2476c5019a9624064a9d562b97de362a8bac88b0fbe20e48ba4ed19b5a579a7f1c25b02ea3f8a9c2d711207240645499384ae833fbcab39740a2eb1ca42f293c722ea5094768962b079237b4b725177910a15648bb56259cb610f4a0d5177a2ee589444291bb8c364b74a6285f5283535f66ba8d7ca9b71d041f494db23f235f66be938e9c8714e47305643a66637e28bbc3872c4a221444191772c86390c8dd92b72372443c2218fc721fa5b6410e8dc727b254ba7e3c88b1aee3f1ca0b888c9c87220c72190fd2aad590e8bb8883070e5894442964323764adc8dc910f08864be4a0b888d2cf6186cada552f911a1d7c6dc56d99112105c39496d908c9555e30d8185070e2234b1f95eb0ebe1f9ca0e80f71102110c04c809702d2555c9c3952f22364f646dc552f9112105c394882b2be254ba87ec3872716222420b872922c6220495a910f2db23c32b3dc6871d663e94b3d55b58bfa1fe4a7554d5910647ec50690cb154e392c5109207257e) (ReplayFast.packedGroup 6 0xcfc0668f3f18e63084b1195d9050a530c9018add234654849559730a7a322048b188890b3a03dc9e8970eac93220c74a8185163e2e9c50690cb154e392c87c90c31cfe536c6308d9322ee036c8fd94a3256a45fc510920715ba110c04c8097257e580c8f49649175e542464896f327b64a6cba180970132110c85996d1111238148fb5743911a31c4423967117de362cba18bf32ac242f454981072cae38ac72c574398425d2494695532d064ecc6408c8329721e9cba18bff180559c620b90d32be2506a74ac553110d5ce62ae97392995476e2a98886ae1f03dc07980ef22fa4e8c74b970ea3cf0f4c1c583910e5215748f353199d16481c54987e7020e49dc98c520b911a31cc79f90f12415536ea6d91bb1b26536c2ae8ded111a4924ae78ed8ad13156cb44566b8aba59e4b359450a9b7220cb3c94db030a4b848878b1f174e28348658aa71c9643e48618e7f22ee364c9bc8c2125de1f7c8ed8391071632442ad855d0aa6520c57a92d71d2a54248f193db2ce247ecafb94571106476c1c8838b0aba156ca418e9523c636941c0837b2cf2536c0c292e12912364c0b7922d0ff24892a2bcadd1776404492f914f28ae1ffca45958b28364a544468c7307922a4c0668d812e123a2cb118bef1f624e5ca7c91a31eda52c477697492b022fcc88295532ace398c692567187220e2c2ae855b29063a548f187df25de220cb3c88812ce212cc79692130e4a5a5c4468845107e347c951522591060614b52888d019a490c91f92a32da204849278dfb1f2a06dc0d796db20d241841059224a3b7220cb3c94db030a4b848878a0d21962a9c72590f922ee364c9bc8c21163e2e9c85c94511442481c2218097257e1574b739309202654248ed88832cf2536c0c292e1221e514422193090aba025c04c87df2912364cb3588472c1a550cb2490b30c361d042fe931d0ff23964a97954b1d661a128edcbbb24be532ca4591fb2c062b74776974f23b62234639946717fe35c464894d50aa62bd2a6ad489174e28348658883154e392c87c92bf240e2884b7390132a122eeca4590c31cfe4f6c808958b2e925354aa98c03276638948799729181e304480d95190e0e08f4b2e9600a3b71d0430d925f108e53c43fc8eb71bf2476c89684b9249550dea1b948f2a02349ab35c09701325224446833f248654b48a093a32c62550c79594830d6e0a9cb35912eac1b1adcb0654db8aa6221a693cbf3237e300c9d98e2521e53496a8c8e2523a1357e6af8d24aa5b490cb68561390d2584a6c9cd93111621a4b80d25f0d665c04223941a9b27222c6c98391071654b469386290c46506aa96c88b1b260e2c3ef83912a5a222c441967929b606148bb8d9307161d4c1c8855d2c1e156ca41928f23c657dc58f8a0d21962a9c72596bb15ba47ec9708c21019a4a8c82996230246041c8d18a931d1635544418a0d21962a9c725888b0aa64b5ca848ba70ea615742ad948322ea2fbc6c58baf21f2430c73f93db1ee62bd4b078c9118be4afc8a99749110647ec553888b0fbe32445d396e3144242f4a1a8bf32c7e440a8a9d5df1dda497c6398bf31bf239ec1e4915324f954b6b1f888ca207317c4458c731cf62ffca1f9103269e54b26c9c88b1b2622346f6888b1b2622346bb94db11060614b3c945125c2110c88795b51116536c441967928a20264221818525c2364c446874d291244ec6bb855d105235e47d2960f28e2389c0ef900106725a8c08295d91d2e3c94a4981f720fa591491a4e27941a222ca6d8e27257e2a9c9038a211106364c446874d163e432cad490f92dce404ca848d772cf20614970910f28a2110c984962b1bde2bd2adad67b0c3656d26f6c55d25ba37b42ad8f16a8f7157496e947a9b27222ca6d8e271b2655e4939c88b24921d4c939958caaf3222c6c9924929b61574a44913b105255e407487df0ea64b74a7792eb2dc153be44588292276364c924957901d21d4ca6d8e2725ba3d4493981df251253bc197948922fe415c79a96f1031209ac6d88d9f2e1e509422983630d762444b12912f0bb649c4170947eadc3026474b93a31c0a5b849da5579aaf2364ab70d6e11bf151eea3d855b290555e6445855d1db31d4c92f8ed89b2745dc44594db1c4e157495f8a21227630844148c5f163e2e9c50690cb11062a9c0c296792b52514490392e121f2110cb73910f2186364c809930925de1d4cb0795791cfe2fbca8491fb19224f6cb018f731b164e7c445913b29b6389c441855d163e28348658a21257e56a487c8aa7240e5b9c80995090ea655e419f90c12c56154c57a539f9dda1d0430d8bf3273e186c3a0930911165bec9ba91fd255a563cb3d91db079e123c1ef925b0e4a41e43ff8dd0a73f5a0c639939f23494bae70192eb216e444aabcc88b0ea620a444181852cf2514495b92a1221e55e4198810501fe0c047959342aaf32204abc83d3095a3772a6dc553110d59e607b80db2cf144ee445913b07220e2ca6d8d270c52188ca0d54dba9b644ec1c58c9107221db461091771116317c58f8ba7141a432c4418aa7030a392c87c90c31cfe156c2ae85532c1e520c91491fb01b645d474a950917de478c9ed8f732bee544489d838b0722222c3ef8dcd22ee44eca6d88830eda0e2c1c8888b0aba583c06d81850ab6520c74a91e32bee1f7c3e5922d2346)) (q (ReplayFast.packedGroup 6 0x432c51096ef1b2622348bb91111c5e0e441c5907701b6061419f80cd25c25a848879515111a033419f92dd0aa6157497784f10a2614442858f172906517c7d793d9108a20fc97387d92cd23f9c93288f1084a120c8308733036e3c049cd90a0aa2b200c81756ef954a50e4b7792d7240e4dbc57e95092a2a4f6c5d78d8b1ee65d24b9a928d17e643c4a1a90c5290e431c7f78c8929724ecc8df8c0f18224dac38695032a763ba45494e37a1964dbc5d392d72a124f6c7b98af509ce2a4c56e8e8b15ce2bf4a8a8baf1b165d24b9a928d17e643c4a1a90c5290e431c7f78c8929724ecc8df8c0f18224dac38687071c6e540c87d5431830e3cfc57a8c21163e432c06d833f019a3b8456e94312d4240ac09081072b5a39fc5498e8124522b9ca848afd27b63dcc872928d21e24314a4390c71fde3224a5c93b3237e362ca39934f2a424d047ca81b7035e5b6c1059068a82b4b742ae84170e521a8ca2f855b283650542ec86dd2e2941de443884b28be1adc35c88032a1536a62ce84170e521a8cae48ea31b5237f2717ce2f23764442717ce2f11020f4c2ce911122ee4bbc83b963109ce1f9c91e96f70a5a157496e94831e2e45f43928f011bce517c7278fa510c2104420e8f331cc2161c8414e2fa2ee38bc2ae91111b264b7479690ad2b9e03a444696e50ff6211c971907520ae5bc43a18e191252156ca0d948527963d4478b85f91f263b1c7d287c50f664c846f98ef5079e0f747e090790cc214dc7215075ab9e223442380e90ff6026404b903720ea156c6fc52e383be46e4971916aa15b444496e90ad111a211cb72855b1e2e5132b72c88d0ff6211c25d96e5211142b66488d9322ee444471794a31e5a4b742ae92bf1442536c6308c21163e2e9c50690cb1e7e541492193a317fe45fc0c28aa5287242b490390f92026430c86d950927b62b749c28baf2de64c5c2ad85532836520c57a928323ce31cc3fd90d31a822fbc5498d8b18c25d24946920714424a0c95f8ba7141a4064ab08bf32aa6300c9d9932d1ad243146078c1126d63a1c71b87070e1a540c863965d1fd25d028f3cba7175e5bcc64892bf141a475ca1a90191ee22a4a796d2dd1112105c394900e9c5f154c4435111a9b6308458f9177174e28348658883154e392c87c90c31cfe44441c8838b19224bbc7178bbb2022186c8708f2d22220e2c717861b22ee0e4444194db01b6479c0c292e1221e57ac8088b1f174e28348658883154e392c87c90c31cfe2eec8708add23d25424a45958b15ce47ec06d861b0722033498c9711221e0e2c648839118422e9cb9b84170e52438c78683c928355cdeb9b963529e21adca0d55eb911a211cb1a963f0bfa1fe4af58e590d6e1ae475a954b1b125c828f3c553110d3cb64408a9107a61f9c79691e71fbe484c745970917de1ffc425883f26e63dcc96b93972a125cda98ccaa71106283498c564998e63184b9b901b1cf538be888838b22ee0e444418d931c5e44448bb888329b6364c06d9649030a4b84887838b07224afcb3d8b1f174e28348658883154e392c87c90c31cfe2b748f4950927b605bc0c296a523f6036c1c58c9107020dec1c88c611e7e5884066833f247e2884903906b2cae580c8d18121020e03fc0828baf15265bcc98b90bd286a3fcc88596350d462224a96924f1f2a37ec0db81af2db64194834835904165752885c88301b630846399225221559262a988869c5f2204b1887e71e5a38bc446945f27b2212c4438185019a4b9caac95c101ee3f4aae0c883111a0cfcb11946d1f2a5702b3dc88d2c6a1adc423855d0c363964a9787410bfa1fe4af5954b0d0a3ad421e967aa2232a9c506911115223a2c44087e70b3a58c458f8ba72196220c72590f9218639fcb2490111776438430d8e95030a536c6308c2122ee15743a0901722c6532c78b8bef2e7217d484b8f7325ae174ca84956b2e924a3475b8883141a432c5538e4b163e5c0a75bceed17e6554c9d98eb7111a5cac64880f52542446476993091de21eecb9d4eb7ac62220480b8f170aba532c2fa861b212e1d043f383d30b3a211c3fc8eb7234a18f49e48f311e9e1e52888cb1f174e28348658883154e392c87c90c31cfe59248088bbb21c23a540c294db18c230846c9917723f6528c95a917f1442481c56e910f0886026404b92bf2c0647a49848baf1dda5424b7993172e9e44443a0888301b6061442395df0ff259c41f59139111254bc06691411f16392407f8105057e3bf2888c88d2222357c6485111911a31cc79f9111257e220c8fd8ba7141a406c2a9916324222bd454995faac933a54b249327108e4f44440859d0aba4914b2488811d2a58c4993884727a25842922c8810fce0f4c79892451e9e35b47c156118aba520c423874122b617f43fc90172c214f4644087e707a61674b188883030a364c066923f0aba458ca41888924864f44a2896992cae576422183eb050a3cac9848f7d216e3c5cb4b91931bce5a52993d64911020f4c2ce88831d2a0614a6d8c611b2645dc446923f22c642e44448c911e3a490c07a81df04fe46e4aec96371e560a8c15482ab264e4e349ec87c528bd42e644696311102220c6c99177174e15748b1948311122fbc92193d12172288458f8a0d2196220c5538e4b21f2430c73f8a911af6404ca8493db1ee62ffc0c2888d247e) (ReplayFast.packedGroup 6 0x42fc8d590bf0aba5a2494f51ab9102156c2ae87531f2e497c8d5529fa17e154c4439317252e528c1c0837b030e2bd42ad855d10521d4c6488095163e223450690cb11062a9cb9280db253e392c56e96bb221e3e5c97e88830fc249dc97052fd95264bf46d197011842566c2a98887111a58843a08bef141a432c4418aa71c964dbc96b95092e7a3dcc44497232e922ffc5dd80cd0ab631cc35b8f171f8a5a4c8df93791ede300c5f9971f29622c2ca8d8569091e5022acdd1d32b36029498791e31ecd50261e0846cad27220c608969321aa1b6ca048f14a87b50f475050bfa62e22141c580952d5a4f3c4408e1f07a6377a9dac1a527694b86441818501b6361c08392e0a5771aec95d5317a62e221295dc6b325754c5e888855d262e42fcad193170aa62204444888d2cc2222cae791baa17f186cb598803217e4d342fa86b70caa425ab30c55d10521d4c94b855b1f2e59841f488870e8222340c280cd27c2401c9a685110bea1adc79492170dc2208ab30d6890aba156c7cb888d22225984074838b0aba156c7cb92970ea620a440187411c320fa444691110d66110495e8715107e1c5ca4085ad2de24b549f194592ba23bfaa40c71f0882200c1f487411e52520492d8ebf0dce117c9328dc52a0e1a4c9c75661a50e53142fa92dd28354a1e074831303aa0e2c943829527c6415cb308e98a62f283495f8a212b462a4c7448e7911022c7cad490cb0aa648a4a84936f15ea221c5f7888918e6223488888831a42061478480db17624f7456e96f3262e561c9c18b1f141a288495f95a92196154c91495092b462a4c73c8e891102220c7848d2117625bcc9b793dd262e22245f795872e92221c56e80db23f622340668185154e2bd45ff8c73252e4b649f08c9126162fccaa98c0325e6317cb2e855d0ab63e5c3a99151252e20a444380cd0e821acc22092bd23a61c54422883f1fce1c7c932842509120f94b8c964f0ee21f4ab2ecc2126f23dbcab38c0f18224dac11e8707223e5974b2b971ca5e731cc7ac92f2a707222c6308f3f246e32449c18c212e6a2fcc7ad930b1e3a42cc0b552f398424bca985caa7110647ec06692bf1442444412c8a0d1eb64c2c0e6833f2bb657d4b2b90cd03e6041408195ff2a414f8606d818522220e2c0ea83131da658dc9f055a3a2ba591c7ac8c2122ba2c7c5068a21257e56a48658553245254249b78af5110e2fbc639888d2222220c5538185019a568c9ee8f731f9e405c92f941a9f9f222c6308f3f246e32447e7968d15223a1456e972f25322ec4b7995871a325cd45f9930b219a2c249a7861b0fce484c93c93d92b813a165f78a0d14424afcad490cb245254249b793dd1ee62bd48888bbb2e4655ccb9a8d191d09547644181852a393f3e8f1861b28095a3644180db1b0e041c96c5439a222195474850338a5214b481955a9ab5250e2992cc8119064c94171968ca823221440184e7202e50447e755d1839e5742b30c1ff2cc13a167428bf2ad1b1eb4b2e971c9e1347ec58f8f08ad0b14ac1e69684a5e32eec978560391062a9cb01539d89de4e72784cf091aa9477630d868b0fea4772a54c883111a49dca5452fd91062a9c97e5111a52e4442b82d54d2e09579e44196790fbe3ffc3e795e723c65a32690c881110647ec55392bf14422a4c58f8a0d15ba42f26bfc3d30b3a1f9c2738d7ea8b717d4a2d95069bd71d7c6f54ef39de634849b05543ac1a550a78ed2431fe93dfe446884718e22ffc8208dfd1efe3c74a504ff591b648fc8ef56138ea6584a85dca0d14424afc85d572f954e220c95f972ea5fb47ec97e5303891e4c0a888c8850ab244429bcd3b32e5238949bc8c5f1fe947461c580951ee93fd66328ff523a24eac78f90c518e643aa952cbef17fe4a946408c8323fa50fc9488e09286d3d3e7a78f311c1544468888884a76b086c9da557587a655d2979cc032e92554c94693b3297243d4979974aae534ecc71295192e520e448e85111a222476c2209110a3b721a4b824ea38e523a8a888d1112d6644448ed915d1101476e44191db030a364c8bb91110ebe223479f8b1f174e28348658aa71c9643e48618e7f20ee2eec80890e11842036c8fd92e115ba47a457395092916562c5d38bbb29161da43b5875f12961d4c58f8a0d0aba3f148ae8e471526452c74587bf2e2232445d78eed26c659245f98e2f17dd41de44191111b261d7c446833f0ed21dac3b6855d1f8a391ca4183c920ee0dec1c090b9030a0334b5e8f7d11060614446833f01b6576c6c392e1023a4894a6d4f7d910216743f391631ffe3df47d5888907d6511c92195ed20b24ba4aee91fea173154c4435077a222364c441876b0aba520c72387691f8a1d7c446833f0ea6318483b8185019a42e40c292b522fe42cca6d50b9910242e47be8c9101ea511a83bc553110d536e4448e2f882e57c2888d1111c5e0e441c594db2a17200c30d855d298a17d4a8554db9c5e4444a6d8ee9110137ae81884f109ea37aaa6dce2f071645dc1c8911125ba536c81884f11bd5536e8bb91111c5e0e441c58553282a2fbc4448d9329b6318483b8c91070222fc1bd8c21163e2e9c506888d18e63cfc5ff96ef28622a94a1c8e37100640bab77cbff1b26223479f8c7322ee444471783910716154c57a941517de4afca6d8c611922308458f8ba7141a)))) (q (q (q (ReplayFast.packedGroup 6 0x522295ac8852ade5b9a91fd2332bb14f0e9e195d0aadf1a8c8e587292ade4ef2afad6e72bea22149ce910d283557d64429489111a4c5c1c88f77110e21a4442855d2dce44444418885082e0614afa923f221a07fc9f3821b1d2e3fd470192b52be237e2b73c885262e21a4b738fc3110215744448ed9250f4444943888c9f875b9c7e1924911093f0e446931711125b9c888894b10d23f0aa96c1cd1cae0964a968d0901ce026401d90631eea07bc92a4fc389ce4a1c7e156e7a2224c5c1c88869039a222472b8bff17de2c7c7bb8a0d2196288495f95a9245254249b78c2115ea221c639888d11062a9c19f8185240e48fcb738afd2a1e4c5c1c88f77110e4b84446888311123c74b358884a5c322347bb888722222224970960f1109543e4408a931a42036c8fd950f1fca54b44428add1aaa468c62f93dd17623dccac390e5237e4a9464893c306264002952d2a52e5a43349a7943e9caf025c72b560fa62e252c2ae960ea5c3220c0668185067e09640e692e11b0e34ec7fa810b021207cc99b4f778aa6221298bd3171109487e440859d10561a8c394921f1eee50e4a305643a98a17d4b215317a62e59548b18880acab5954b59946cacab4c5c2ad946d0ed2220c2ae8e4701b6105c7e295f125b151b6a3693170aa6221c351855b111a5954415911128be15748e992972d5a3e5cb9290e326995c96443818711160c7444688832e4a0334a278ea72ab234b4b688f95034e34ac79781b51bf551b6a36855b0aba1d047cb9603248217d4736914b1bf1580e58f8a0d21964c5c2a992bf144256a49b7946d24525424b9e855d0ab647d4610874117762bd4446965511163cfc6308417203631cc8888883154e47ec91b920715ba580c64892f12ae6453c3b48e4722ba3f141f28a931a422ec47ad93631cf62fd4b8e96c90e5245c4751963ca29f4c5c441965511162234888923701b61a8c2ad945f108a20fc96c910f0aba3e5c20b92ef21c6453c7e29526a8db51b4b59946d282a4c5aa36d3170aa61a8c2ad855d222220ac441946d0ed2391c7e280db082e57c496c5655a62e59549ce910d28354e76440859d27395956b2a8c21262e1a8c2a98af5110e20ac20b901b163e31cc4468a0d2196156c3a993a7252e15748e99259262e1a8c415855322221d4ca3692892d5a15742ad8f9727c54a2688893170d4620ac2a9888d0ea651b49d3883f108a157494b855b251149665dd910d1f2e37e46ff9259012a061cb568c911d823fdc4418aa72e4a2a4c8d080cd01b647ec77095c51d4e4b5c745936f2ab22b749cb8bff221e5424a1f94f927ba4bc4ab990e521e234b47ca96d1295238fc3b981b51a8543c64158c5f251a43c48629487218e3fbc64494b9276646fcba7971f2962539caa852598aba44346fc8f97107e21143a98fc507ca49643a086a31056221c3a991d3252e061406680db27c24b647f39151221e109424496c10922499496a9368a4b3220c92c9459298a16b496a86e72d814f8e2ae87531d814a2688881cd0ea61d048868f971d8251647e2838b062603a43eb87dd251249949f196f1260151b60e6888d110e474c94b8883030a033419f80db2b8a38ccb5295591b0e4b64a368d491d26048408281031ab206dc6b293e903d9595698b87370ab65954886954d26ad3b06760934cac871574b215317a62e392cb598884a62f44444468889262e42fc44588851c96354c44091ab1a1a5ab4a854d0d8c36200c04a82712486573ca63902f1f5e5b4427a84f10caa3434700964f2a55354e72591ab262e22246a98769110a444404a8f711dd24fd40ea8f992ac637fca0d4d53ac8e392e8d5888d217e222c79f888518c24c5c5f78889163e31cc8888a0d2196220c55392371c9632446a9922926de5424b9a8d5b2e6a220c85f888b111a444491b91ab019a4c5c0c388852d1a1db4a2f8d2d01e6012472491e30c365012b46c88522ba5a326adc88115260c74b92962123f63a2cb9e93971ee65c8c5ff97491ab61db43b4876b1e0e468c8df90ed21e24314a4390c71fde3224a5c93b32e0a30826adc88b1106356c444944f1d2e5c9418e80cd030e06c412c945f1a5a3c1cb208fa92b8a4a5c69f8e9f28195a36b4697351106354c8d5888d217e222c8889237262e061c44293d9267e03dc2ae968aa7b3220c6a9888d11124c5c85f888b110a46acb9a945f27b2444406681870362096430d87e724f249dca549623261e34f4024900aad1b5cd44418d53217e222c4469111246e4c5c8d58187110a036cb46964122ba4cfe7d4888d019a474cae292970aba156caac933eae6b2c7c4418a0d21962a9c7258d53245254249b78af5217e222c4469111246e32448d58f3f18c24c5c04a8bef111231cc35d86b326f630845dd973d1ee65cd444191110d721adc85f888b111a48dc7ff920f0eda1f9c7e9520f8d721adc7ff888322224c5c85f888b111a48dc8d58885241e4574b45573591022a4cb9291fb1d162b749cb94f92e462ffcba49735251a2fcc878971f218a52c4a4394a72802431ab46c28311060334a27968d2da2477c1618ea6a41f22244458883246e59041ac835b241e478c7734d538aa62212b20c8831112222c0d88259063a5c94a278d5b1d2e5902907c883012a4b846c3920f1aa64d528d5c8850aa6221a85fd0bf11093fde3f08ff6a17f) (ReplayFast.packedGroup 6 0x3a064428559110a3a04b0e90f91102139c90f90f9262e58744409749072202549e78553110e21a48888e991ee13a0688888892c3a5d2404a90f911024c5c1c888690aa6221c9e78f711d3302547cc80fd1d315876446961d1e7e5d2404a8a0d21f22a4474088810b3a3ddc98b8391163e31cc88890cb11062a9c0c692371d16252c4348c91228e318494b89290aa6204c2ae855b279e4f4c443922926de3e5c07780f31fae2ffca84973d1c8a406c20b970325e24394ba992c500e23a84b8b8da92b923664b7b4e4590d23084430885d11020e4458f8bef1ee65c0cb9190e90fce39128a3d317111a0e44441894b2e92063404a90f91102167441484b3273a1f8494b8553103615742ad93cf27a6506c4438f9701de03cc8d78e05221a451c6fb888900e2087ca1e9108ac3b587487c8881111612cc2ce9749262e44444a5886910064fcc9ce87e11036204c2ae855b28363e5c7fc85f51f9a222489a81d523a1587644190f91102222c25988292e92167498b839112964e743f0961d20a2206c409958528364db42fa8741239d43e6ba49317072243e494b94a2a1f3154c4435749910a3ddc8dd974920362c7c50690cb14424afcad490f92c862a4c74490132a123ddc86190d92e7a39e4440888d262e0e4435188831e124bc46908bb1177655ccb8f936321ce154c56e91fb154e2bd44348c2110c2217463993e1192255bc79f8bff23ae46fc63093b31c4a43cc6018bf52e3a2c2cb6487290fbe186c9de8fb32b063aaaab7d3172e92252c445910d2add560e1e79582aadf222c2f287df2ade52f47e25749910a3ddc8dd9317111a4444b21888110d2308450690cb14424afcad490f915263a2480990c3163e542486c8f772e7a2fbc7b98e7917760e444418d211e125c7cb918bf32e92554c9d98e251dae2c7c50690cb14424afcad490f92c862a4c74490132a123ddc5f78e791102220c7849723111244445dd8d212e3e2fccaa990c321b25cf47b99749262e22344348c21276638948fd80db154e218442e839118e6594479f9205246e3244b949567203a06145ff8c0321e6303c608936b21aa08f488f92a31f160cf419483eb23ba383ab28cb1f141a432c51092bf2b5243e4b218a931d12404ca848f7717de39e444088831e125c8c5dd8d212e3e2fccaa990c321b25cf47b99749262e22344348c2127663894553839118e6317c56e93e1192259449599567264a154c57a4ed791163b5cb9550ff83a6075caec501d95ba28344438af3203a43fa9f0d643110222342a98887252e4f82b21c88522c6590c44691111b92222c91b8f71262e3ddca8e8dc91116497c57a888d222248dc6488f3f18c221a46108a0d14424afcad490cb21f22c7c56e90d123d25424b9e8bef1ee62eec1c88c73154e481cb81972f2e465d24b41972d17e65c7ca5896c9294e523c5ff91beac87220c7bb88850ab615747cb9642a4bf154c4424dc9a222221480b9317129622346e4923724be200c7e6862d2835497e44691111b9248dca8e8885262e252c92f4dc9a52e1f84442882909664c5c4a5859d0aba54741c8888d2956586c6e495e710063f342ad8f96abcf223498b83912a3a22142ce84b30fc24a5c4a588292956586c92f8dc9a7c2372292fc55d0c36497caf394caad0b1674b424dc9830a1d043e280f51da644648d78dc92c795476443855311093b5e91b8c909eef4c5c1c88f77110e3b5ca8e93170722444443481cd1dae544c44488851eee221ca6684e7243e4a5ca5154cda62e0e44888888d10d2073476b95131112221441594cd0d76105c96786fb0dee3ddc443818710c2217444196212dc60cfc02780cd1c3e416468f96f6aa3b220494b94a2a8c3222420b8e5328c23ab276bd317111a3b5c445894b110a1574a8e86a31e3a4bfc44095cf217650e487188031cda4a4a85dcf1d17da2c7c7bb8a0d2196288495f95a9245254249b78af515ba2b9c57e92ff152642ec6d193dd1ee63b5c4459317111a2204ae78c912a3a406c4348c211e7e31841c88c731a422ec45ff919aa5ff54748b188849e3b54747bb8ed7110a444498b888d111621a444383912a5a458c440551d963e3ddc50690cb14424afcad492292a124dbc76b888515ba444498b888d111621a40e68c2118c22bd4443839118e622245f78e572a5a490c4408a912cee2ffc73c90bb19225c0c9ee8f731ee2490c79f8883154e547478e833f030a0334974929925fe588c5d891a323353b5e4428ed724923fd276bc8851dae5222a4ec1cd04aa527276bcff51dae57d421d844322224c5c43481cd0722223412c8e571eea514c10d822926a23b640e683132ba24f0c14a803b20c607bc0f64ff59dae3ddcafa843d08864c5c434888722220e444468ff520ba221444086a308864a5cb298ddf08aa518c2ee941aa0bb220c0c28443252e45fa7fac1cd04b2395ca29821b1fe93b5e7bb95f50886444498b8869039a221c1c8888d1112096472b945304363b5c98b8869111244440e695f504b2514c10d84430722395c7bb843b110e417444192871db13b5e7fa924911093fd64418ff52d7d41769a8905d1dad57d698b839110d244440e695f52a26522444255f5abea4ad444094112dce4ad4afa8881262e1f0c999910d28362212b3bd2db2ced4ad698b8869256a22147bb9111111a4c5c1c888872a5a)) (q (ReplayFast.packedGroup 6 0x3cb412c821d278222048ab81cd27ce4e8480195d722223cb486f8887027243d40c29117067e0334890947b2b7d575e87a888b2cf2221c0c2911728f64e528abd0f5110e04e44459679222e0e1c7c08443030a05a4887930911161f7caef83df22ad3b462738ed0ac3f222c3ef874b2bbe0f7c8969172ab7f5c6cadf559fab3e3b729cad39503fe07f4b0f4f978e8253c43fc8f971e96575c21283eb215e3922ae9c0951a22574ab9fc75f2c6a1adca78941aa35f0f7c6ce91af0f821a128b9d17311155466a8c973f18e25d1479f92ae9fa336e48da50f5910643d46a0d1170ff6186c6a053df8b3a15747e293df1bf1582688b874b2cfe58247e891170ff64c047d28fe10d263c1287acf59222e220c87a8387072237aa87acf2d222222044418887222e43d4a43952d0ebe4b74b7293109e87434ca0d5311908e4c447a153a59e5a444412c81cd1cae445c09c821d274a0d1c2ae947b25ba5c1c2ad9544a90f220c7c691169a47123469150f59106222c6f69116aa6b445c2ae9534aa33546487a90c5290e431c874935f29354f060eb93c0a7df222488b888b2b7a4fba930d26126c93cb6796916311113f2e4458839222e1d2c2ce8fcb1e9a10ec9f655a5a22e156c2ae8f970d46211c2fe87f9082e53c4aeb941b2b2e56947c88d3508e61b0c9b84f2d9e5a220c44080db1112445c3af882b0d46211ca5d8553110e4a5c96c94510886222420b87292be2403a6f2c887030a445c2fe87f911121d7c41586a3108e52ec94b855b0aba45fc7cb80970132575ca7594f12bc20f7c6f2941b241a37f4702888b2da254ba906d10d28355d1e4458c5f1e3e5d1a7eec7df2c7d47b69d991ecacb3445c2a785510d3e1c6c2ce84e70ff6105cb2c93351fba48346fe84ad10564d2283dc8890d4620ac2ce84e7082e41ec9948e9b28c21bdc37d9033235a48c46fe8db50afa3eda918c3cd29da48c483c4db58b3a12b427c8db51bf93fee20f8ffb11121a7c3fd90810df21bdc36f8e3b09ea13c476e93cd292d441e5dd9106aab7444438d872b070e54faadcd5b911154abe86290e9255d47b6b9f9745218a3a1c8f690c6ae8f4cb4b9f90c521d25d1a72ac75f10c2210c41151eda1d2526c79f8c7123d93f6e7ed89031ca94c062fe83e90e824c042448ffd0b7e16b47b2955aa3eb1574434855b23e9445e88b8e810706445c7408ff7111a0a44b6788850ab22234740911705223fdc44390fd110a44449c5888b21f2574492450f9911a3a047fb888721fa221487c938b027249ca87ec88521fa22248b18880a1fb221444691171d02222488882912dea4b3444486a31eae3a4288bc885111a3a047fb8887222e43f476c888b2716222441584f509e2105c2ae9440a1fb3a041c390fd111a3a047fb8887222e221476c888b2716222409c91110ab24d64b0b911723762212b0bc88d2a0a0c7414083691c66585c82a917f293a06140c093b11c56464416b82d9233a4ddc9f450fd910222144468e811fee221c76c888b2716458c44450559ffa16c48bf4ed9a22e22142ae8ed8a85322043f084e728514fb62ce93eca22f445c441888d1d023fdc44390551116221409c90fca0ab41542ac8884a0ab4154a448884a0ab3a0440e8e81043a0e1c4468ff7110e0da409c87532716220c066818520aa399444288290aba48ec69780992242488c7d6963b045a036c81095e49f5b186c4418ff7222222347408887030a0da4066888502720e1c3a9938b20aa0874414923b1a5e026489082591f5a220406d900d251d411641a9044a47748ec8bf941d1102377c3f084b329560f34a3b4fad910e220c0c2888d0fc23eb4af1927724f23814a0e8099224d538e5ff94e29ce339c485e8bb12199342e6858d0f1fa9445e2ac88849c670cec0c48e329a0f341c88b549b9916526a874cc8929355bce5d896f2a18b3244862558bab1643a2a71d4e321d13dce7b990e8a1cb562c8725395a72a2232893d1271105483676e920c9a6b11e469a500d8ff24032905d20b1115411642f9044a09b0e148265381870e4e027fdc8651ff53f8e1bd8fe2aa0b04d4a824e198e8a3862688cd0b1a213fde2a988849f5b405c7d68ff6a7cb22049f2859d2b6d43e674090f9243e22341489589110e0da4aa68ea9111604e4b2f4ea99d0243e4888921f1a2622341489589110e553409c96cf2e662204a5185591109487e740888d2b12221c87c921f2b12221caa690f91d0244443a98ea9100655943a981392e6644f49655565aaca187caae92c11f9a4b2a754ce8121f25624443954d111a44444418ea902720254ad38e812a9a025430d9589110e04e43a988692ca6553404a9589110e3a0444285592a79594e44096532bc5569eab281d32d3e5afa90fd38b11154b2ea518880ab13154c442554d870e3a027fdc8011ff5411638f87dd2089525634f94949cd70f041ed8e6aa09b0a44ae85261911220e435492609fbb16747ee83e12462372c254904d2a994fa69f495889b2b365496550f9910a154c87c56f581d25bd270fc553110943e64428e81070e43e283cc49f20f143e64438e8121f204e4a5194431c3e2224b1d888b243e3a04446888721f204e4a21888922223aa4ad392e9281603bc962842521621d042ff8819280d487e90f8882ac7744349ce963aa1f31564442561d910222243f0883928c1) (ReplayFast.packedGroup 6 0x4e446e04eefa1ea03a493f8095070a4f3c442527f910a49fc77790f51bca0ce488881cf11121a8c415911701ea105c2a9966d0ab20e2c443929725b21ecc3e191b92232443c04c809728aa222c95c8e75283653049674de59112154c2ac8de52b4a2202777c88524fe3bbc88b8889285e440444486a50d4e1a8488b90f501ea44441c2967511161d2c41c813922324f9487a83850272446407a91112cea07548e38888a7cb22049f286c1235144068808886a85f221493f8eef222e50bc88b90f501ea44441c2967511161d2c444841702724464aec88810b3a1f84a378fcb27de12cc7df86fd083a46342bf872d0e463d943a28ec2a85f50bc44355d9a1ea0e1409c911901ea4444b3a81d511125664919829b053a3da4aec93a31ba63cda777c8890d46445c2fe911121ea07541c2927f01ea221444484170ff23bbc14392372ce63d5cb758887027241fc44490f501ea0e148ef85591f0141fe88c88810b3a51bc83f8eab105637064428881095a167487a8dc11f6e1efc3d891f2a0ff2224415907eadd71d04b7591169ddf445c2fe90f5070a49fc4428889082e222c41c874b1dde445c3a58889110a20e43fc874121ea0e1493f9111062637a46fb96eb110d3bbe4408dbb0b3a12cc3f08fcb2b7a3bbc44392971f6e414420e848d2bc21cb439191190afe1e5c6fa8f5eadd75bac2a890269bef43d493f911106260e146f491170bfa1d044428889082e04e488c96b11b1a3704967d2cf11115ac688785932d61471eacc923305360a74aec93a3238d49fe44488850aba445c441855b24fd52be8fa88889ddf3bbc75652cf9d564b3a8e3cdd3238d477e87a838b01be44440ea8099012e515481b92cd034e477ca578df6a2b343d48ac9110a293026404b91df229145660d890372ce5372e87a91171ec2405aa37c3cd28dd433e87a91171ec2506a804c29b053a0bf48044e4d9c9a433a80bc885202e506aba8d11121ea07541829750a07b0e0c09c8d172e363b22a37c48f08d94436a78910d1bf1548ea91946ea1eb22142ac90f4a9830f04a6051c791123cdc4a08889111620e488b874b238e105c2c9903d1b964564abb8fb91f4a124ca59912d1b9e423496a4f37a22e222c3a591c71112105c2c9903d1b964564abb8f37092652cc37d92d4a9db53b46ca909ea9b353b4a6c4d8d9b1a19ec6cb8d9a9f73222441c8fb8a9931d2c444883929923ab26dec88b09861fec4298dbd28ca492aa19c7372865390688b874b08461cec2a8885327f2110472092271a4617e4728946aa1eb154c87a50278bfa1fe4a7888531dba409a720ce4107c64ea2aa7c88b0fbe445c3a5871d0c4a4444aa786430c9a1a346d79046a1eb3d6444390f5030a3cb488b911104b259e43af884725de3ffc04a95d30b3a1f9c1e994ff1a82186ca9f921310c21fe42fe8eeb01ee13ac27793af1e2e075ca27804923aa46947e891b51f663e2c2568f4eaba73ffc04a91172cf21d7c7969111110e43d4440944f2ba60e44b1a822126f6186cb1f864b2d1d3ffe7ff96312451494688b91110822123492893df0ca21adc98d56318aba58c4a4183d3222e44443fc85fd0e82405ca658f4b1e2e4bd43218651230a1a127ffc88721ea48a488b94ff1e5a44442ae8fff1aee061406d952d2c653ffe88b875f222253c43fc85fd0c363baca7584eb1ffe190c78b92f49aef0f4c3f391170ebe44444458d772bf25adcb0686511f4a499c2ad8fc4a4532c7c50690cb14424afcad492292a124dbc88b96790ebe3cb488882591842221c87a818515ea220454991fb01b639e49cb8add27ba51ec7f195df203e073476d8bff22c60e441c088bf1bd658d45538d212d4a1a8c9aa96f323462fbc13590e52ad246fc9d98e251fba3184a8c8f6f180653cc73881ff1de5458e79691112bbe51ec44090f5110e036c0c2952d2c6744440e69117108e1d7c12c8db9272a4b749885395908e1d7c3fc85fd0e82186c8ad93951b7258cc110824eabbf51ec58f8a0d2196288495f95a926de48a4a848a931cf243d444091fb272e4f7456e967918422bd488b911117763e34aef94f122c61fe42fe90110c3655cc5538d2107be3d0c63094e129d653d45f7971d0c965c2ca7194f3220a581c790928d2aa647b2a3dd117111651ec1c893faa8f759e462f8c21222e504c5f78b1f141a432c51092bf2b5248a4a848a931cf243d444091fb272e222ca3d8d212de644444439163203e55a49b793dd17fe562c9468f1f1aee0614b52948f237e4ecc99690c5154e1d7c3ef96b715ba2bd4ba38e871ede431c60190e929e652e47388c7126620cfc6c381232125458e88b960d29e2506ab3ccf2d110e59e48b18387222e3cb410e8887027259e41ab875f108e4e2c88881b104b24f0487a818501b6437c68b96b122fe3eec8878443012e37dc87f967d223a342ca3c930906c20d9c3a19099274a400c0fb9360a1331fe46dc96b8a2c722042ce938b06ae44440d8838704b208749e0911722c641cc84c8e2124a218ec32886472d1e07348cc8e5708864e1c2ae95972cfa4c24aa192451ffe37f46ec908b288959e688883871e5a0874443813921ea061488b888b2cf23e040b48443221e4c248ab84b32c3e4f9c44591170e961f7cb5b8ed10966587c0ff81fd22e63af4aba912ca2af43d4443888b2cf20e1c7c080972222))) (q (q (ReplayFast.packedGroup 6 0x3b22964d0f501d24c0c1439111061649fc96481cf29ca0cd47ac969f222254e41359164a593220c88b861b25914c0e981953722224e0493f5303a606221491f90f5209a0a44888888b24fe1cec220904f1102167471a87e11b1e22042ce84410e76154488b88530eda4e742a78df9267a4f342fc909728fa4d9cb4d8ef91a29413e88b9303247e43d4a9b8885111641343b68291209e220c19c911127f2411493f90df2af603d421184410e76214c14e829b039e096410e9233274639bc12896ff04d609bc91790a324ae121cb4397130fe6124470a557b910a222c981904d0eda43d4148923f209e220c07a829d05361534abd504f88821cec88b88530986413c2db8d23210e4e641ee850d29f948fe91f927f110a43d444396851106413417e829d0536222c44087e1222243d471a957b09da58e291fc8872d0a220c82690f505fa0a7414d9537110a44442ac923ead0b4c0c443904d21ea0bf4220829d05361db4a9b888b24fe221488b91112d0a4444a9b927f2702221c7d390f5209a0a44445876d2cfe445c98184410e76348c6fe884728455a16440859d1c6a1f8478183d52d0a4df480490f70aae55c48955685a22243d44408e351116139c3f09685222e1cec691912d22e53e9e87a904d2606110409c829d05363e9c8889537270249fa7d3cfa727464152826d11124fe54dc9c09303209a54dc44588850aa243d488b9111208a3904afe88832b324e749c4504da09a445c93f8887108e444487a95372606222c44285fd0e6e58242ce8e35233e56643f0818508821fe43a5862f1b7239647f08e2b2d221a146ce963d2e664caa8cfc883110e467c0c391170bfa222c826927f0272211cb0293032c124cd425f933d26463f244038885222243d471a859d09ce1f843a596852a3d467e9819117111641344438139108e22142209045233d58269819117209a49fc4438139108e444487a9537111622144409599088241144419381233f18bc39b8d23233e5822826d117110e04e4423911121ea54dc981888b110a4134197874b11021f84b0d879f2892445c445874b110a444487a904d1102586c3c3927f1c6a16744148f03079a4cec2088fb71b6e5262a24c88301ea0614a2481b71a6d54dea9b88870aa62212822c5a3208954de4459537110a4e748678884aa3f1cdc88b85fd110a547c848879d1b5637f420888291f6d54de9818441110a54dc44196b12a9d54dea9b9116a6072214981911124fe43d46e5821d03aa400c12c93a11ace3544b4f8d130132025c7a994790886221409c971b22ca46a2981c553110d363e6c79302a353222c4148743222e1d2c8d494ab1eae4adc6919428a56f04e487a8f532222075444180f506724aa40c292b71f3a351c6a581f72cae031c9dd5165843a444487a81d5062603a48b2903c9b97372c6b3d27f222243d46a88099012e3d4c12c81d5043a51e4b4f8885222e220418980e92dea359c8fa91650672400c77751f5a22e2214a7890ce9d1b43d41c58e8d23ea2212746d27f222243d40ea8e57110a105c88b8e8d0b3a211c351855d28064c7c1e98f0d0d8e3e4c7c88df90bfe37fc81b912922b14c7e4428e8d28064c7a894d12925b54c7e88b882b11161d3498f84172b7a56e47d293de9d1b49fc442911711023a34a0990f501d244440ea8e5704b206c4b3990370076026492a906d03de415a746d11711023a34423888521ea03a4888831303aa1d7c2a98887252e1a8c4158f7924fe395c20b85fd0e821fe4af096d725b246e4b1b9119221e026475d8d8d22b2527ab6bc8850ab654d44414e8da1ea03a4888831324fe075472b8259110a445c746821d2d3e0264a3c91591ea6222cb6b92cd1ace06949d18e030aba443480192a922ca3bbe441903d2a6549fe442855924fe3bbc442888910561a8ca6396ad012a444487a81d52dfa167488b85fd108e154cb368e550ff2221c94b87c50f661f0c42e9491110641ec729913529bd531e1c590f4adfb2204b56d6ad21e93bbe44285591dde43d407a927f252e5bf2777c8851dde531c93f94af21ea22042ce888309ce2224aad8095070a44440e78271292a58744458287222e1fec20b903f2ce63d5c93190812a8220c437b86f91b5a53b437c90f5070a220c88b87fb1d4a510aa76c887098653b484e8eab228a394aa63ceef222243d4826927f1112556c0e78883070a221420b911704e20254a4a94c7012a43d41c285592a79531e44388530986531c2a88da127e222142a88e6d24c253247338e6a9b43222c6d08f5724c620dc41885b71ff6428aa63c889012a43d41c29111039e09c4a4a94c72ab658bc11282231ed25734966882b24c5532688b87fb1112105ca644eef9dde1a8c4444eef91063bbc440888511124e4c70f90f5110a222444091170ff6405493f8095070a04e4a218f992cb203f47578dd29c3f59644435393a22243d40ea8eef11062204273888924fe025488b85fd0ff60e149c98e1f21ea49fc1c288831dde04e44428095222e1fec6e9822504464b6c2ac8f1aa727221c42984c327264b0c7918dbb01fa03ec75782450e823a74a038571285536ee88890f5111222046dd888b110a0e14b398f57105622142ce8889082e4d24a568e829ba7444487a81d5110a22042ce888924fe025488b85fd082e374c3a0882b108e5364a038ead084a) (ReplayFast.packedGroup 6 0x1894b0990312a0a222a9a8c61b294a220c0458553110e4a5cb2d935111123a4496e85d928354d4694b8f7102e6022c12e935120aa222c04592972cb63dc443496810ab254129a8d1990436087c9a885591ef55416446950504ba022cb268e972a62517282ad2971ee2022c2ac905527fa59340719548a0ab3dc404594a511061564b639612aa470d2ca9152978aa64a5c4438559294a220c40183e9011645847b890551f6a1d04a1094a31af93dc67b894a5110635fc4404f718aa63dc4981808b294a220c440965b108e156c2738fda9ee3186ca52888311023dc4443929701164c0cb2d94a51106200c440930d294a220c401930303be2234719888109ce022c12e91d52e6651d47d19199281e341c10d81f903e24b6c1f496f1214e3c442978e2b2df209fc8428f3d296e4a046b096e8adf322043f3808b2df2529444196f107d2222c2598753105244cc6d38e4ea61b222441587e7261a393c75985ef29195ccea52888310062234045973310d2222c921924d229a46cc96d855927d545363b488030fce45341f492851c8e49bc700842126b64b6cb785303a60652947c68882a607154c44393032b76220444694a511064e2c44486a30116529444184e71ec6535ca168817102a591a9c5c8031102186c9c5888b0ea6207478c53038aa64c0ca52888323f2410444086a3285a20fca5288830e82200c1f484e72432386430d935d1c7a3c3a981c6330c5a506a820c61b294a220c4408f71294a220c8fc9041260656eca528883298a17bc9988dfd1102221c35d94a51106386440183e909ce486420e93d51c1253142ff88890436087c5f78a9125ee5b1455292d715ea2ffc7268add232e564c86c973d2b86598c61090391442156444692ed111609fcb32825d01163dec7cc9627222a3b7c7cf8f952392592c1ac836305da5b4c76a503998c231cc4409039152255b4a7c95552e4646fc87693b32972482c7b78c03220e355ca585663a94a220c40184e72cc54f56a5288831006139c04587530ab21f8478c8f7b27aa21742968f3310265492981d4a5110647e482088872b7652944418881298a17bc2fa93311bfa4c0c6308bef294a220454892f72d8a2a9496b8af5110e2ffc6398bbb1c9a2b748cb959321b25cf4ae18fbd184237849468ba72ad640448df93b32972482c7b78c0329e64804a398559163d3ef6a52888301164a5c2ac93eb2de2156c7de5303a94a220c273808b0ab21f847bd930324b956ee44094a5110656ec7b84d578ab22c7aaddc2ff110256ec17f80fb01fa022c6ab8ff0ab77186ca52888323f2200c04588892b7620ac351903b261a1d0cb5c4d57a94a220c40184e72cc55ba68e496e8accf599c6ab95ba9b4f369c90d8fb6acc7156c2ae83e92cc634727dec3e90e6e3ef4bad8f129f7b10747de8ef6accf599c4445353a6a6572a789c73d1e254c0e1e5941aaccf1c64b334fdb9106201c7ed944ca1eb43d41c593030aa62212981d303110a445cb40927f1a2253dc9da9303110a43d488881cf1cae221c88b88470ebe432cb6a828905164e8c95d945f10d64a5cb5f50cb9a2249fc8888bff141a432c56e90ef21ea586451092bf2b5247a48158af5232e461c74790d9260622144418559163e368c9ee8e8d17de407c443952d15222a9444092992de655a47b9911709ce1fec7ed855b0b3a37b43af855d18424794a4192511efd4ed688890f5039e395c9da9676aa5b49fc68888851106445c3af911129ee221ca9692dd2dca4c426f6c885110637b488b54f7910a4c0c88b9681110e53dc0c290f501ea49fc88882591a22073c72b9117110a58c4acc95952729566688b87f90e8217f4981888b0e9a22144148d11108e43d48889599255222049ce87e922aa167425992b9202e35cc35b93cb235e3daaa7bc8852c62220aacad0f522224ed414a9594ac63445c6f6888a9a233444b1894f71106456c87a9117222248dca7890b4ac63221c442963121ea22148ad9487222e53c4423875f222248dc72c8e2b01ea4a5c2ac941b28a238148a45631ac622202688d27f2606445c4429681222243d40ea8e571a22025496d93cea2b722142a9915b110e54d4441818521ea03d44429117019a4a5c2ad855d1f2d456e445911726061d348ad8799108e54bc44287f921ea5cfc3e1885d10c23c2c87a911124fe09640ea91170bfa22143a094eb1b22104420e8eb128a6491c72d5535910a156ca9a5303a606444487a88851a264ce444191171e0654ca689cd13222243d4981943301ea5bd40ea8885222243d488b87f90aa2494c88b85fd21ea3d849db94dca8675bd44428d13222e4c0c93f8847110650cc2a891170bfa44440d890f506163b74a358dbd0ede153cb274d13adea43d4981828724fe44440d8835706163a346898d5103aa096410e809729ee51e48398e5f1106357403695b11fda0cdc79d56f5a1ea5bd407a9303222259d4442927f110e4b2488890f5110238d42ce911707a61f9c7b0855d234d5bd64438f03910649fc442911121ea4b244408e350b3a22041e987e71e054b2698190f5222e211c07492c9030a5bd4317911121ea445cb3a87f90bfa1d0433c8ed321ea4444b3a8741222e1fe42fe8d6b2b3e1acc7e856f5a59243d4074813926060a1c746927f2222075412c821d2dea5d44b4f907328f25c6c19b8d171aba)) (q (ReplayFast.packedGroup 3 0x624aaf88891056599c70383dd2c26408c8cc922b108e35bca265613a52e022ca52888311161f7c3a985e52c2652f48149198a397154c443516181164d447b881732a464a5ca52888302725934aaf916102ce457c7fe8189239654a441588690e32551c226844b283635cc20b92deaa534664a9490d3275a0f8ca0d552984ae54a4446922b2d5e55fc1a79377204a4cbc90453538aa6221a915c2572a5204e4045888d06d20a04abf922b204a4d4c82f91bd03725b42811c08b02724584b2d88690e76408c818844d0896223472383692d5e0a0481791e326a646f473995ab2da1557e045813922c25b1cb2d955f10d2) (ReplayFast.packedGroup 2 0x221487a91cb294a220c1c8838b205e13d42788f17124a1574b5994832a1a516c7d7502fa94a220c8e5839107165acc401902ea39715648e5935122c2154c4435351a6a24a5c7b894a511062224aaf9352a397472c04592972cb64d447b881732a46529444181392c9a5b1c0b3915f1ffa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000080a00000080000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000080a00000080000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000080a00000080000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 179, 205, 207, 215, 235, 243] 0x808000080a00000080000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

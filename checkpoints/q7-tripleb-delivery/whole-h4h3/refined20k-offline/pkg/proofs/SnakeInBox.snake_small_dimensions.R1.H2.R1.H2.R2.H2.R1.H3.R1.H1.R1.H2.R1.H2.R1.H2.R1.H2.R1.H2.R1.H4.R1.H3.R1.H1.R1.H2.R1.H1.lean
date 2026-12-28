import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf3de0258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11d80a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x125643484)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1338b6)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdbdb035e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ee76282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18620c21803)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xcd593242)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13466127c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1368bc)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe65c5250)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x149e8c288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5d03a)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x109145) (leaf 0xfb5ef3dc)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11f88e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d653278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1722644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x110e1a432)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe0dba24c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x144e82502)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x106605262)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xd4da2246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1408d0)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb5563234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x10815d) (leaf 0x11de34270)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12a8a4)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14f69752c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 10 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x11e88c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12964b276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xea1cc32863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10e615266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12689c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x141e7c4f6)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd159b244)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb155b2b4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1378be)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x610a212422843084)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfe5f525e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x120890)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13165b27a)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x113e2043e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe35bf37c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1448d8)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd85a9248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13be70280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb956b236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12b8a6)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15369f28e)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023f47d8bd)) (.fork (leaf 0xf61cc3583b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf5de4258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc05792f0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13b846)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10d613266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xdcdb2362)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x140e7a284)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19222424809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xcf597242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f84e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9028a)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x72064)) (.fork (leaf 0x14622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc758730c)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12f65727a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1b22e44c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe25bd24e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145e84506)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf616c1d81b)) (.fork (leaf 0x13e2444788b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x132834)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd65a5348)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11b806)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee5d5254)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14785e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5602c)) (.fork (leaf 0x1021f43a86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12e82c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10fe18268)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdfdb824c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x142e7e4fa)) (leaf 0x1f63ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x137e684ce)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb355f2bc)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11be3026e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea5cd252)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14685c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f73ec)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xcb58f240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x13365f27c)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722dc5a8b3)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x114e22442)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c1380)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x148e8a288)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10a60d418)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12581a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13d673282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbc5712e0)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a844)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1488e0)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f636c5d87b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf4de2258)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbf57723a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x126645274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744c895) (leaf 0x154878))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ce12266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x142854)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1322240c809)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xce595242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x14585a)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x6704e)) (.fork (leaf 0x20220438861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc6d8623e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d84a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11161b434)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12781e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x145683504)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x107607262)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd5da4246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a66d280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb6565234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11ee36270)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xed5d3254)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x15069928c)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x4e01c)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14a864))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf8dea25a)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc357f23c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12a64d276)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c440871)) (.fork (leaf 0x16e27c4b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x134838)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdf5b724c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14267d4f8)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1376674cc)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ae2e26e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe95cb252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 20 6 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x640a813024043084)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfedf63ea)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xca58d240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13e8cc)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3ac568ab)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde19c17827)) (.fork (leaf 0x1a224446889) (leaf 0x152874))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x109e0c416)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd95ab248)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141852)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122e3e272)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf0dda256)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1546a128e)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12d8aa)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc157b2f4)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x128649276)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2644b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10de14266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdd5b3364)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14167b4f4)) (leaf 0x1f63b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x102dfe3fa)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x122894)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13666527e)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63cc758e3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c69128a)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x79072)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f82e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13065927a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13e2744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11361f26a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe2dbe37a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x146685508)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14227c1081f)) (.fork (leaf 0x11318f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x108e0a264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x124898)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13b66f280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb8569236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1398c2)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeedd63aa)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15269d28e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x5a034)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfadee25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12c651278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110619430)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe05b924c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x144681286)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x105e04262)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x123896)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1386694d0)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb4561234)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x138840)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeb5cf252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x10a175) (leaf 0x14ee9628c)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 21 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12620c09803)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf83ee)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x121812)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133e6027c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668c5)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x115623444)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2644a893) (leaf 0x153876))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10ae0e41a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdb5af24a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13de744e6)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xbd5732e4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124e42274)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c828)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1566a5290)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac6d87b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf45e1258)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11d88a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x125e44274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10c611266)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12222408809)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcdd94242)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63ac6d8cb)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x116e2626c)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe65c5388)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x149e8c516)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 43 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x6604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc658523e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12de54278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1b22644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11161b268)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe0dba372)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x145683286)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x106e06262)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xd55a3246)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x139e6c280)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb5d64234)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e635270)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xecdd2254)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14fe9828c)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x87)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf85e925a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xc2d7e23c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x129e4c276)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10e615428)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdedb624c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14267d284)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd1d9c244)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13766727e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a62d26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2402803004003004)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf625e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc9d8c240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13e84c)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x147e88288)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd8daa248)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13be704de)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb9d6c236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf05d9256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023f460881)) (.fork (leaf 0xf61cc2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d82a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc0d7a2f2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b8c6)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10d613424)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdd5b324a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14167b284)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2444688b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x122814)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13f8ce)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11862926c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14be9051e)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x73066)) (.fork (leaf 0x18622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12fe5827a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14227c4e89b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1358ba)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe2dbe24e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x10c16f) (leaf 0x146685286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1422741081d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1328b4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x124818)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb7d68236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x139842)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d53a8)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1478de)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5702e)) (.fork (leaf 0x1021f42e83d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12e8ac)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12be50278)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e27c4b817) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110619268)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdfdb836e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1438d6)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x123816)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13866927e)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11a804)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c63126e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x108175) (leaf 0x1468dc)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x11620c05803)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xb212422809) (leaf 0xffdf825e)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcbd9031e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11562326a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x128820)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x148e8a512)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10ae0e264)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12589a)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13de74282)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xbcd722e2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a8c4)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf25dd256)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x155ea4290)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 47 3 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x110a1f)) (.fork (leaf 0xf61cc3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf55e3258)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbfd782ee)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x126e46274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ce12422)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdcdb224a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1428d4)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15222414809)) (.fork (leaf 0x15626c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xced96242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728e3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14b68f28a)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc758723e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13d8ca)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b22844c889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x111e1c268)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12789e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x145e84286)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x10f18d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10760740c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd5da4346)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb6d66234)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f637270)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xeddd4254)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x150e9a28c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x4f01e)) (.fork (leaf 0x102a03) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf95eb25a)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc357f2fc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13c848)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023e440879)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1348b8)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdf5b736c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x142e7e284)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd259d338)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x137e6827e)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11b62f26e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe9dcc252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f725e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xcad8e240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x132e5e27c)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac5d8ab)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x114e2226a)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x148689510)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x620bc1682b)) (.fork (leaf 0x1a228448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10a60d264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd9dac248)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1418d2)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf15db256)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x148860)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x85)) (.fork (leaf 0x1f61ec3983b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf75e725a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11e80c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128e4a276)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10de14426)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12681c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x141e7c284)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd0d9a244)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x136e6627e)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13783e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14c691520)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2102202402803004)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12f8ae)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x120810)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x130e5a27a)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da394568a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe35bf24e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x144858)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda19416825)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10960b264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd7da8248)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13b66f4dc)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb8d6a236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b826)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x152e9e28e)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5b036)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x107145) (leaf 0xfb5ef25c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12ce52278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x110e1a268)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe05b9370)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x144e82286)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x105e04406)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xd45a1246)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x140850)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb4d62234)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1388c0)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12a824)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14f69728c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14620c11803)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1005f93f0)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x121892)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133e604be)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8c5)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13683c)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe5dc4250)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14968b514)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x133836)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdbdb024a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13e675282)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbdd742e6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x125643274)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12c8a8)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x156ea6290)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc412453b8eca20aa0d6c81f035a207429cc5d90ba9094640c858304a2160229bc4ad08f514ce61d835d187914b66428379190d14ae2a4882a8a1f143c40a4529896e132a293c821034207120bdc17b10350896112825d0665143e26588ab099107260e488208943128441341c5838a208213dc27b1049073e0e788208a1b188c33444f984960914191448b8916209a272c1ab034206a40d6881f06461fb42e580010a920ca2269c5890b1e0a8a267c3490a62158c29544bd839e22040e444a982ea206a253c5fb0c0620e2252c4cf1029128e1f883c6893f1bf4381883885471b2424f42a185420a8c19144a186021abc24fc6cd06651276269881489370314063832a88f31f843ea83ce88ef0fcc1e344758d0a1a241944473878e11c614e829b06450c0641386ab06021aba237c281050e0caa235cca319650f0e1e18af688cf0f0c57a446587862bca227c3c315e1112e1e18aee871b0e345044447871a281a222c38d1409110e1c68a0288830e34500410f821e27ea21fc10f13f110f608789f68877043c4fa4439821e27ca1d5c3ab13b910de1d589da886b0eac4ec44338756275a218c3ab13a910be00589cc885b0f044ba442b878225ca214c3c112e1109e1e0896e884b07fc4a943b38766250a210c3b312810ede1db8934878b0edc49943a7924a0f141d38916883f0f14489441d902618ea20dc8130a9910664078540882f204c2354219843220a2209c81700ce0ffe17a80b685330a6419143fd846609ca1fdc50d0a1e20e21efc33b09021a3c23d43dd8176205a1edcb09161608d611a882487872bac0008aec877b277c29e89e08763175c2ec85db0bba0ccc33c867d10710ebe0b8881a80d7126c035881e875727441a489d2821f27bc4f8810d90360434087881f0a9620aa1cac9df10e227821c9ca0b141a0e3e09d881a871b27f41b189fe812b12f404a8820816726f44dd898f10d62642058c9a50162269a005c00b136e26944d3820100160eb41e089b7016625944ba898700160f040ff89b7016626e44ce899f131e26444c1897307b6258a100c97910ce25ea059c9a7134a256c42e895c80170f7405983c112ee0eb44b483bd12b20ecc4a48201071e0e4c1ca83ab071a002c6588caf11b1002e00588e6871b0e3447a43ab875e23fa1cac3ab12190e4e1ca891c871f0e3c4964201876224ea059c3c1075a07fc1d983b7131626344bc897b12ea25944b3895b12ba25544a1893501660e9c1c98915122e24444828201120502ce492891f124202cc1e143dd87820eb40ff89a11346263c4c883d9130e25d44b383db92a6252c42c894c87b326444c7897910c625ea1e2c3c512020cdc48143c5872624121e1c4e5102d0f064b5834d12d90eb60ff83bd12ad07fe1e083c3075a0e9c1c989271252248448a8917122224140ff890287870edc49b43c1876625121dec3bd076e0ec449c43bd8766251a1dbc92f000624c21d9c93d067624fa1d8c38f075a24aa1c7c395071e246a1cac3ab072a242a1d5c3af075623f21d7c3af076232bc65688d68763002c47243af871a23ca1d6c38f074e24621c7c395071e24221cac3ab072a23ea1d5c3ab075a32b465588d4875b002c47143ab871a23c21d3c38f0726241a1c7c395071e23e21cac395074e32ac65488d2874f002c4704395871a23ba1c9c38f11ee0e4c1ca8ca7194a233a1cac00b11b90e4e1c688ea871f0e3c1c98ca9194e23421c9c00b11bd0e3e476838d902223a2005c80d11b50026004889b00150e06004889900150de6004889700150dc6004889500150d96004888f0015001e0048885001500160028849000d0d8e0028847000d0d360028845000d000e0028843000d0006000884100050d26000883f00050cee000883d00050cde000883b00050cce409880f10690cae408880d10650ca6407881310610c8e4068811105d0c86404800a86331fc400543138f8e002a188c7c500150c1e38a800a8607192c00343018c8e001a17fc645000d0bf6321800685f718fc00342b18c32002a14fc55f000d097e2ac800684bb155c00342518aaa001a120c553000d08fe2a88006847b14a4001423b8a4e000a11cc4a9000d08de2538006844b129400342218946001a10dc49f000d084624e8006841b11e4003420b88ee001a104c475000d081e2388006840b11bc0034203888a000a100c441000507fe21f800283c3001c21e800483bf001c21d8004835f001c21c8004833f001c21b8004833b001c21a800482e7001c219800482cb000c218800082c3000c2168000829f000c2158000827f000c2148000823f000c2138000823b107c004411b8836002208cc3ff0011045e1fd8008822b0ec40044113875e0022088c3ad001103f6181800881f70c0400440f985fe0022076c2fd001103ae120800481d308fc00240d984760012055c239000902a611b800480f308140044077823e001203ac11b000901ce08b800480e301e4002406f80ee0012036c0730009015e038800480a701bc002405180da0012027c057000101060288004804f013c0024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfcc239430d975e2ec4313842e861720ac1f7842481df0d2418680f301dd083e00082150616083a1cbc349026a0424077433b867614da0d6c1a103590bbe0f7861480130e5c00482ef080a108a2ddc2b310b60aba266c815099a229424e41cb9042157c43d81ca895720742de88a70b750f46243834d0bd61b6425543cb905a0f4444083ca879f0f3c41643c7878e20b2358c3d110590d1e1a3882a8ba7174c40f45cf8b9e207a2dcc5b9103916de2db881c8d5f16f440e45d18ba2207a2e6c5cd103d161e2c388188c3b000430e46ad8ec220aa355c76910551aa63b1882a86f30de43f946a78ebe20aa34fc767105502b605688148997132c40a44c98992205234ac4cd10291a261a684aa8d031ac4413467d8d5a209a20dc10d083519e6000820e8ce71abc41346718ce2208a337c66f10450cfe19f88288cdb0d24077430586ca0c122b0c3630ac1016619d805884c7098c4114669866e00a20bbc177103509861308822848700141214345868a20a219ec33d10510d0e1a1882886830d04414435186a220aa1a7c34f10550ed61b883b482b3056440c415382a6206202ac00300a905560aa881882af055c40c41b38366207a0dac1b5103d09d613a882484d309a4411426784ce208a2c2c585103116062c088188cbf19a441145f38cda208a13ec27d104909ce13988248b6b1f3c41644fb8b6a207205cc0b9102d02de05b881687930f2441644f7839620820e6c1cd104112f625e882089e713dc40b447b867611ea231c4fb102d10d62798816883317cc41043b78012108a01dc819105203dc11f823b083100e601d80391046118c40c4201886a08044e289c7137a26ec059865f0402271405989bb137a271c2828817134e26ac4ca83b712f202544bd465f902a033440b89a5135626541db842992f213144bd42018cbe10a44d389a5040210a44d286790cbe19cc1db899712fa109c0ba848b08420f14323841f121e213c48846798852269432f88151322265433983b68403263c4ca8201076d19ce4bc808112f505460a8881884ab095412d83228cd720ac1fa882b021607fa05ec0bd102d199e36886d91071191e3238922885310a44d743d787ae31ea332c3d718f1197e21489b08917122c4a7417582ea257a327c81f00ce07dc0d8464d8cd6208a325c81d0bb616e2324cc5d0f7a317a309cb5f05122d82307ca950bbe2a5a2e5cbaf0d9e2ec2263c0050655128e56881ef159d11265518aa5152a2a5c5448883150110be36988388857172c40f426584ca208a212c23306a10f664118269109a09920bcc17910350f0636586c710710eb6251882c824f0e640938374875719640fec4550cd107d62b18567065107be0f781f503fa206a0fac60f102d07be41081ef03ea207c3098816872b20840eb855e838f20840eb81c7071b06ac0d4832284f309e4412434b869620aa0ffc39f0b05043e19b84488183207c2a385d90b9d02c6347868b065102be40b83dd10b6030204dcb5f05262d82005c3950c920e3408783b313da0eac2158425001607fc1d683c1139a26ec4e7897907b202bc4bd8979137a26ec4a5894d0136131c40a40af92a6259c058897b12f226f44dd895b12ba02bc26b8816816325d44b189731312267405889b2884b10944c1842f01662662215c42f016610ac4ce89b50016273a324c393142d0e565158a290c9228641ca8a1a8c930ecc4f4843f088e10de1c98a14876710dc3248429136a0ecc215899e8c93272c21489af134a269c4e489bd10da26ea214c3b3133626641ec83b7874e25fa1d9c3a7084a26121d3c4290c92192c1d983b70c8e0e9a325c48b12a119260ba89608c8f209440d8921009a247a322cadd000e2b7a321cb17000a2c62320cb250cbe2c9a2e1cbe905ee2faa2b4c82918aa0e2c62b43d78ad231dc1eb8c748ad3170c416438199260e0464a442d9936002464e442b884a26242168175075a2592212c42b0ad2122c212456982ea258a245c94b103a122c4a6439394160e4c4108569141906c60d8881e8c7f206c0c1803f095105d64ad806912b905c64dd89bd0a42146c1994073903605c403981748c7b0d34195463b8002093410a820e8c6716ec40e462f98760da461e462d8e2218f2108c817042212b625684af065118ae40e87d50b6d090640e8241047e16da2d9c5b31039189e5d78bb10db6209a14cc29505310f5e1eb8828879b0f34416458384660d1a27ac5831031084640b84f50422189627f833289a3134440a435986b20d6c195461b8106021419146198cee1a041994211902e13d410884f28bef1aac41345f58a3220e22f8c6d70dba0cca1c5c38b0f62208a2f2c82103e2178e09184bc87770efc1dd81c48bc320ac11583590b270d4443a834a8b1f164c2c788388b2f16442cb88388bab194419445c998fa0fe463f45c398ea31dc3eb88268b6321cc0bb45af8eea1dec41c457f8e561ca4194427784ee20922bcca4714b915be3148332817f02fc40b45658d66209a2afc1c7104115761b588368ab714042c4861a8ab3206c0bd88750951155e632837118cd155643f81c68aa720840f585268aa330ec61e87810f060cca2a6c0c1102d01ae19986290d6501a6034806b102d152e5c18b968a8b2fdc1b28bf88a7f320429f40bb902e07c405d45418baa207a296c52d191514fe2968c8885ef)) (q (ReplayFast.packedGroup 6 0x206419587370062039a1a5c82b069622241a7420d88b608343a347bb983a30ba10ec8270432203410e463394d629ca2f8c1f10391150e5d785f11761106e40e85350bf618ca110c565044217da1d4c41b0752150a3dcc25904a60c8a0f4c1e903911ede29883288f6b20840eb81230391077640e85d903b91ece4158c2b0a661c8c6198c430ee91ec657c821915f51eae54a85e9152d16d646685b48f0f1c6c1f2871d17a21c7c22f87868f3b175c3ce4231846220aa3d4c6290ce20c0c2b24321914219ba0e8c81f0bb20742158c2b1064220e20eec81d03ba075c31985351031037e4de89bb01be038c19542318462164a3d0c7a1102d0e760f9839d076d1e9e0c683b48f4307c405b479d8bba20e202dcba71779016602d80588f372ef45e84799904207c409c81c48f230124092452783da149a3c4c7a50f5a20e23c3c72318221dd43c2cc210ef730cc62143a198ba0e8462f47758d72170c2968665086e14fc1c047739042075c2f247718bb60cca3b7c1f3106d1db612c825307191d1e411845b0f5e17ce32688bb0be517462ed84930ba1082e40a882308b219343a3820b114613423b5c47f08f513de41081c510f213da3b4c45b0c9a083610684f48ecf188c104c65f041219c2035c82709420a8c243806a8ecb116427f84d08ec70a8c19986290d011d861bf81268ebf205437c845d0e991d3e27f82248e9b2054244860109951d2e41081d503ce12f23a4c7e1104d1d1e10582090d291d1640a84fd0906129239fc73f103d1d0e1f9881e83a3151c2e9415983420742073c81902a621bc0ac40e581ce039441b472f88a6043a096c12d06451cb622a810e863f1cbc416831f0e5a20aa3a0c815090a13f42524539903e151c29c473f891e176c2a088b30ba1074604481d08b63206c2d884a8824b00ac04381250cd11cf61188678834f069c0d283228e77085419180f3062e069439cc1070cd90c7618e831b06451cde0bf8183065519de04982ed059d07460f581d7024607422c9c593105518c637a882684330864318882287cb2efc5d18b85171d0a2633b828910450d5e415835707ca0d4239acc191859113e6058bdf089d1c365da8bc88897112c5d2470b97162e9235acb8b173d1ace5b28b7a8c8f0f6c5a7464596722d3a320cb3916a9108621086408947128c320464395362aba30aca9b156917fe2398a848bd729bc54245bd94de2a2a220c44114b90e4e1c98a388ad3287c51c455b872628ca2abca1f1465153e22586b51741112e22586b31719112e21d864716f910ee21d864516cd10ee1ed864316a10f6e1ed84210876112c58043db87b62cea210c54f08421854563454f8a6e17ac5584537891616f454e448b88e615a4543447388e6155c5384473888214dc52f4441887211045244439872610e451a439388620e4c5104029801e003419b804709f200a2003c5ff000e156a236c2f70e1511ae3e0846c887f201c38643a9900e153a10fc3a9043d0e9e1d3843e878b0e9c4d583c50916270a218c3a7086211ac4d643d788e60f5a360c4730d811ae635c86c08e6730e46244731986e3122392cc39188d1c8e61b8c468e43304c613471f9826309238ecbd508c91c6e5d68bc28e332eac5e14717975a2f0238acbab17811c4e5c18b988e232d6c5b8470f96ba2dc2383cb5d16e51c0e2228b4487872aec1e146f1957a0f0a36fca93154d1b6e5488aa68db32a4c55446d594ca29ea367ca6714f9002e0058a54888f002c529443f935610c21d3c43f074e260221fc97d132d0e066468380886f32346484201840228f220fc2011475002e100800b147d0ece20f8a2284031b3c21b8447087e08041d989ea8d9f107c51346c9883e28921c0cc8f070114b6641852c87af31cc1eb46c198e20f5a332cc6f0cc911ce62984728d7331442394467989e119a2e1cc4d08cd11965f3846488bf2f9422f454597c615142e18bf08a8b15145ff46b597121ace5bc864796c619165a6864387b62cda222cb070889110e5828442887b2c0c21e464195fe10ea1edc44b0c82190c57e83db1619190e3218b1a8c83190459443c3959a0f0a219cacb0865109e564842689472b14210444b8c2a112c3228ac309462b4a322c64515c1185655685eb953216f6541856994da155e52d8537948a1106518843987262872218c9c107890e4e2458393088210e44f189bf08610e4e1c98a0e891726a4235c97d132505d64888174885b243c0ba438188d610b41c08c98885b10b4650446b88d6122c1c08c96891710b464f447388e6318c2b48c5a88e7155c635446788ce31842b48c5888cf155c634446588ca170c5fa44658a8a300a22fc45f0b862fca22fc5451801113e22785c317dd113e2a28bfc888b111422783db1629113e3218b22888b19045984443888611141ed8b12888b190c59044438c822cba21ec43d08860f6c58844438c862c7a21ec641165910ee21d843d07b62c3a21ec643163910ee3208b2a87870f0c21d84a315b510ee3228ae88867119c21984a315b110ce3228ae6884f119421384a315ad109e3228ae48843113c21084a315a910863228ae2883f107c222820113ce10f220fc39314250f161e28443087610cc4f243c5872628420bac42702ea122c21083c5083e191a217c45f00722052212cbdb17b21bd44134423905a0fbc2394405905a) (q (ReplayFast.packedGroup 6 0x19763e5881e8cb7197432d8328915320c43fd882c900b205c0f88804870f1ebc3ff4385870e0e1441b4115822a20da452cbd108bd228e09b889d809219a23f5c25f0d591a1e41686870faa167c3f546af81320c8a2dac5b5105914be29785d90d5d214e05f832890630c5418b83228b6720742d984fa827f0bc416740bf82c204fc2cd8830812b022c04783228103020404a8814817b205c05e8853017d1b26364871e910f2214443883690ab10e422085790f7a28b2026c04d1035153640b80bd10aa153244dcbb9113321245e685448b2f29042cb8a4281a303442828816912f205c02580ba912b2054252889d09a1223e0f8881a803b007c00e89bd1376037c0688815108e205a446cba70f371e6c22f48898a661544415488796be1c345b0488596c22d7c147882485230a3c14888368e1b0a44412444f8e1a113a43fc691104d21f641b8391030a12a22eac6570ba9201602580b88f6720b41e4888d079d103e207880510411dae066851b10291d263a4881c8e87123c3a144978b3a125c3b544bf8f6612fc4bd80b3134e2694423807d131e10c23d9c815132202044bd87b28d2712dc23f859d0d2521ee095812f064516ce45c85b281d303a41954879903e29fc3078a89153d210e40c845d108521de40a89910f651e162e188410f0921ce62185c290e300c40c1815a85730ae441347df903a17641d346938d26125c23d437b86f61f7a224caa5089229fc5444279839a21840e24277904a09e444382768bd3023c334455d987630f4317855c8a7b2a542f48a96833320640eb8152832f065c0cc883681ef03dc29e881890c70d741b6882b06561e0443142db85b620da436c8411841217e05b885f017121ae29a833290d3000c15f832a90cf04241a3486380060cca42ec6390c3905de40d817710a605e2338c1ef0ba5168640c80f702a9014e1ee8053016d03de07b882881030204262881688ef19c410483030665068e2d081a3103d066e41681a108ed06565208a43032a066c195462589fa189242dc0eb06550136026882490b3205425a84a48fc300bc3eec12f02a11ece059843110762692216c81b020a05fc0bb442586c60cca1d0c82907421f721dec3a1084a10b45b78b8116d21f821d9c3bd145e206c40c8a1b0f7a0ecc51b8a4a8f0f0e84212842d0f0d1dd61d087b28e3b0e843ba46c9884a1c72227c42d084a113a2a2c4250a89128e1de86c887b71ec42514175877a1ec40ba83db16a910f63d8843c8a6f0ef40ba85371569110e3d884428e071ec4381484f877a0eca1c9c175077a0e4a100c3bd040110860ba87b1077a1082323c175077a1ec432345ff877a05d42ff448b877a05d4245454f82ea1ec41de854e887705d41de87b108762dea2adc175077a156a426c175077a14dc5574441877a05d42204439877a05d421c4431877a05d421840b3877a05d40594473877a05d42398a8a8dab002c36a46cf80161b3a225c3bd0f6205d422546b987421ae21ebc3a107ad1b061d086c088cf0e8423345c38742170a390c42d0e411c7e216871e88bf109422f4465884a2f5c2324849885a303a420c42d1821086610c8826901b04d409b83228cfb042c0da41cf9042073443481ce8b47168c410859f103e07ac4208869039917b62248a6914e517a62f685e906650b0633e88bb0ce50ae6379880c849f0ae41608836849b09341278322908f26f428289ba908b07ac0e648438c021602318c175077a28bc22042858c620b5c375428385060a1441b444d88d2113408748418b3e168c40f81a303d6073a41fcb4b104a2db45b7883d8c262d4c5998b3c8b2329043de859110311ff65b48b6b0c262ccc32247cb8b9a22e421545a18b422072223c5db091e173a206c40d082a20b43fe8820883f0bdc139400b877a111c20f8a2d0c9220f4005441f883e002a324c7bd143110b6602831f180d0ef641489df13c210b41de881c885b03dc40c43a18c9220ac1d0881a82eb1f2c0ba842f08591f2e40c883f02ea1f2c40a8461085920fe411842d007a05d23d8c7b1104d20f61d982008ec71d8c41344958982125423d40ad904201f40f887b480a3014c02880ac85ff208c22a83ab05fe1932417c12f105d07fe0ff882a8ee7208403e87728c3f187c31a861c907726f406689ba85fb0bf434f483584660bac15948338982130c19447a9904e1ea44114831865215fc2a484ce8ba3174440f482f805619a221ac4f3040a10d23f5c82d0fd616d2409c81509fe11643b2869591461a52408c5010a0620e233ac8230cea1e8c33847658eca2052407c8270432203624485f69017205c27e848f09e50cee24a833a90130e2c4144807902a14042fe849c8fff193417f865e8ff3118422e8669025e20623f9c81b0092206c1cf810b026e0eba3f8c8210c1218040e481231031097627d825d0b711bee37d882680bb00bc334405980ba016217ec2fd0d4d1f865bf8787972a2e9c3c34321864219c2145c28b06551f7e1bb88368fbb30d439987750faf310c6228533185230ba310c6210c391f4e520818f14851f460b380e68f9f20742ed8487074d175e40e85fb0bae12aa1e2cb8f17462ee21d3c81d0b6e22b42dc40b3874e02cc1e247cb885a00e40ba47c996d21f1e59e8b528f8b29042c68a428f832064091834e8f7b29040c38a42858b2ebc1628bb0869f) (ReplayFast.packedGroup 6 0x16d20a8c89509a211840a845a391e620820f2c5a708a6143c40d81e30b45074e41081d303ca0732491c6470d6524865d782bb1761247e3bc877f1071241e41589070651247607b8156923712e422984ca9233176c2ec8762922f14841994915896e125a489c459066523ce0e981e703990cee2ce833a839320840e981e7039103b641182d1106e09a407682ce83d320840e981e89163208c017866904e20992332cc29185e22c229fc6650a7d236e4618876822b098c13280f9022921de379868310ed22e641683d307c60f3a459c3d307aa20da19fc749067d21de25987050dd510a621488768b93172446d485591e610a442a43c3916617241e143a18b920e821dec8b30b920ef2318c8f3085218c23c3c5c90f0d1dd62e487748e3b172438e46b391661aca0bac8f3085222e40ba4537885223cc29b471391661c4a2a5c8b30a950e4e2148392884323cc21484208c8f10a447986468bff10a447985fe891710a4479848a8a9f22cc47984291172153a2adc4290ab5213621488f31099110621488f3088102ce21480b28af323cc2bc447391e610a423946d591e61b52005c8f30016299453e444b916623cc21488b9089514b62e4852c8a7f172429f491191662dfa487c8f314c524364798a60921722cc5c049098df2118426549078afe152435349059056116422983330afe0bf2481c82d07a60f8435849018c4a13523b8c5d90ee100a601780288df71bec13148ff81e619b2048c02f012200a2463c5b909561d2446348fd805e011247dc0f709f5045e414882d07a61ac408b8344887723cc4598429169610ea47ccaa114d617aa30cc34d0c31185630a842691ef206401b80e9903203cc037c38902a10106037804101d10bce17983b6913f0cc41a945c98b92227c4158c7d0fde31fa2e4c5c9103d227e63e83f718fd1b3e4798a630d9d11265478448844b089424ec4a5113e12722efc5df037a207a094c129103523d622887b6844b13ec11285b88e7303cc39c48f394ae068c52c45ed903e2a0454685ec91e320b414b88ef87e62242144cb5f05122d82448c82d11220f1a473cbbd11cd04ce4368c32825b04cc09648ed8c860f6a217c42f007a2062475c82103da025427b48c9952a06e454b4515904207b404984f68a2726f44dd85150a2620e221cc429102e26944238438886310a42188876885325e44bd84290102205a2d2ca75151223220d1c1a30b4a2082474c60916ad239e45287848cb3194c32c8328912322441e64431886202cc42389a691cb209c377856491c7230c3cf486790560c741198866872f0c741cb48c18a76230434f42d589a2129444a803d03c60542168c2d105a91f7640c802b0fb9109615f86d7084919be01c80370cdd238625c872e909303dc2d9464b884e2a7c559407780ee0caa219c6410fe10976325825c884f22e421343c391721b6454783c315461c0c55b87110866152c304871516ae1b245b687231702212438e43db91720f6a46fc8b908651bc645c86f091bb22e41e146479172191a21dc8b908750abe1fa8061055d1096212832a91b715141d08c1d182d236641081eb0389011604880450cd101d64158233061601d41a348d78d22209a46ac10b06a5234e159806d0559234602487f8919f2d6441f47a1902e012c3d048cd8b962e6a319caa30892183c319452b87e60fbc295881e8ce3205c02580ae8aab07242aa867091970b142a1800306b116565208595148523265508a690bd522c66208c170e69228661d8c3d0f0622c204dcb5f16c2026c145465790660ca432b86ea8b0f161c4508584918f03dc19f48bf83c61b7a07bc0f7103922f60cf81df0ec516a6410813b0aa5169e2d385a9065122ee5af861916c10b76412839f009609ca16dc2dd05b50ae63d9881d0e920ae228ec8150a3e116426445178a2e14742a843dd902e0bc4023866901460f722eec5dd0b9d22e656081e3157d08061008a2f146d22ce5bb8b750d22209a458cc3b091a30f2457c60109f50e961d2882487bf12dc1ef44358a16144419942d9893210d2169c2cf05b20b4c41b45a58b4a2072456c82500960bc41394883830a060441b4865907217743ec85b890c70e34418866c90932e4c6218ba718662ef4452886c9083286c2b48819149629343de8a2d0aad1ec6410808903ae155641085550391149e293882084bb097419945c78c4602c430e45c597722eec2e58b9b0d69118e2e38462821f043c39787b088c7205c2a385c508c50b5616a883688c71894231482f902a121427e84d08fe32da430988248f6300f441146df9042157c43281cc8db31b7c36c8a95152e2a34540888314fd1c8617b82ad045a209238fc817134a10a4059467f96be2d84309867f104511962328720887b119438f4427884e10f2100c20114a11c8642087208a8b210461144458a8a2ed45e7444388861ec42228b468d5f110c5a1460988862d022a2c5451091117e5e9845e8c0b025c35743a5874a206a25ac081096a205a262c081098a205a0f1c605103a18240f188148c0b2064302881c8a5f14bc40e4447888e207a2f9c5f90fe10566205815887570eac41140bf82ca02fa246c36f10c509e613c882085830b04413447d810a20ba23dc59d08fa123423d45ef8be6208a1c7c1a3071e17bc0e245918b22290a2b4c4a30ad11f2e0f7860d0979)))) (q (q (ReplayFast.packedGroup 6 0x2e9c5c28b9281d303a44bc4195970a29cc5558c6d143620640ca8855152a2a5c3d585a5037221a45598bbd084e22943e484650b9224441e2889884e320544d389a5117e25520deca95152e14f40de81b9098d04062a28c3280f3200403c40a185d6091c16b40798ff6208441680a108162064412882900f2024c08084f703e2206a03cc81910420284412882914d220b4411824708160bac16b881d102a312c40b86f30966305c08080790246206a03cc82d052e2244478881910460e24088881509122084614882b104a01e44288c3b187a16d419f87830f660cc449341019046091c4c2812f01c50206410812303e21b7c27b81e30102132a071c1ab03520e34418898081af078c2d940a1903220b440e8a691736028440a8991085221044868a7301ae038c3b9881a81c72e1441188250c262d2c5e28c6d1556183c59a8c291056286c4278201121e29dc3678c4b102e26940ca89bd13760074288850b01c6154460b83c3084a2eba06bc40f1059028640c882d0142035c4c787731035035e5348819103a20ac4168829104a262c0508271134e02cc420890d14e6208c3098b4b178a31b459a8a1b109e0804367890f14ee1b6455588dd0e0620843078c291736312c0ca89bd13761dac06b85210aa2305c3878a7f07e606840f6889109ee0a7414d808f012a2e1443d883101e60f0c3368101125509c637984891042230c44788b10246206a050c98b0de620742448823104a184c5a5881910520e245e28c6d105a2cd450d884f04021b3c4878a6914ee1b6455588dd0e0620843078c2910562e6c6258817134a1c7c42384b31082243453988c30dd61fd43fb86ff032a263c60b80a1034606840d581a914fe13e438783d9187630f4138877f0ef211f43ce88391062260a050c823071200dc13680a11042075c0e5881a832b2cd450d884f04021b3c4878a770db22aac46e87031696208c41286130e22112455b88df0c122d5c5b6890b0e2631b440c88550b7a2a7c55984270f9224445ca8ba70e360f9445284650b9222644a2898707b6190c5c28b8f17462ee416282bf032a28bc245498b881e20b24b4c123006e075c4b48278911f208425986eb111e138c27b881b00fa216409189289313310c38e4987966a208c4128b4b0c2624ea4c2c823035206ac1268297071221441c688311295260e2fe88c69163208c1c481a9035613e4458829b062a252a458c1a9071a0254458498188e2252a219cb350866208a4bfc82307122054244882d1056025c04c82cd059220c4131833f085e0c0433984d10c4a151c34f831912fb1ddc408495589662554375497b903a167425b825d040f081c26546fb902a122428085fd0df525b650d8819103628bc3de896c8b6b20641c48c3b187a0c9c3c1878100de205424486f3096616d2037c81903ae01ba4bcc8210c360e52088c82101120e5203cc82d07c20474410840b052e2cd4555860f1436213c100890f14ee29fc5468aa3156e237c3048c6d0d9e1b6446e870310462e6c40c882516960bac30982470e222d5c16b8b6d102a263c4858847091210c43898841121a29cc43c8ab3084e1bcc3e48911172a2e9c38d83e5087a1c8c38e8c43186621b422f89450d6619141ed86430bd621544d280930dbe19dc03c81e303b20b442878111125d25de5a98970884b10945d842bb975e2ec415d82c3106d01be40c803700dd1f8640c83890fc125d655b88de92e7292c486426d84da098a240c481092925c65b48910882707dc209496f86c610d2136c26d04c1259e54f896692db155c2bc48b19046092c458496b807200dc32f496982ce054a24ac59d0929065e5d78bb112560b0c15d819684870a04121496796a62acc2138b3c8c9f041c3274947928e30f22b0c5d90ac125965de86c9114a1dea4b1c57914e919fe2bc85ea8cf72d7c5b0867f0cf620e24b0cbaf17620b14212495f967e2d4a212c6dd084925762f588ec92b72e8c4accb6912222e3a4abc7fd1221255627184a48e1f2e6c5468633156e237c3048a89153e1c3c5ab8ab316da109c4858b3d0e262d4c1de48f994ea23e23f0c7e1103123e653f8879151223e24a9cba3113525465598426929f15e453a8a8890b70acc469885a929b263c40a8817134a211c2ff426784ce208a4a5c22d0cf121464118247116200bc164826284d31f24488426784d221441334949887a117c3bdc72310da1dec38e494786da0dbc195494597222e8c5c285c4817b017c05e491d8b7216dc0f1891c8e73069439c46ad9056151c3c186ac928714d425542d7852e0b5c04482ce90bf019c42f494192761ad219fc749067e0f2407982a0927f1f6c3ec88388c8f191c21d86b3127b184c599493b8c8a1aca42ec62310b918d62cd859d0651177e42f8816899b2a542ef8a9680f3071403c855e88af115c27f84cc8c4318d43104939903211743d7825091f70d141a1874911f524de41080930f3124d60f782789267206c1cc8824926312ec2598527102d24be411803d0229081e10384a48f932d2c4128823166a184c3e4492d871a0f1a495c2c506560afe5d782bf17611ff65a58825167e2d4c3fe4869975e2ec416288690a8524a60f181cc8df71bec24e8822924f0b541808624924b0d3419948f382260b4237dc4cd085e127437d84a48b6b189416a45a78bfa20e22cfc59f0fd2) (q (ReplayFast.packedGroup 6 0x78c0ec86ff102612742658745104a2d2c280855107460e4421288e3063e22e423c82b9106e221c1808663124214f41e144138826205a1e1cb33078510963d1866110721f642fb43fb904206844758107084902d63078a80815b1fec416840f18da1fdc3fa8aab104201e432a8a69103a2e6c40c8c4b103e29fc30780b5103602b440b89a50e3e21044868a7310f22acc2138a2f12da17ac32183db1052305c50d884f04021b3c4878a770db223745468aa3156e237c22186af167e2d6438388cf12161c4c40c87bd03ae1bbc5e28c29105620945a587fd12222e543c38ba7187630f438d83e506de1de43bf836d0d9222943e080df0b92005c44c8429128a0fec3238991091212cc22c86eb09aa1bfc2d34429987630f42a8836f06da18f21efc8150102198c15c411f8f3a1f6448e40b59032206c3de8aab1436213c100890f14d229dc53f8a8d103a207c3078aa3156e237c4c784311082243453988791566109c35788150912047c36786d911ba110c3fd882d081e31b441080790dde2f145cd83a5189620945a58b570e0e20fc4858713145e25b42f5864307b61ff44888b95174e1c6c1f288a508ca172444c8945016a2f146258b95174e1c6c1f288a508ca172444c89450912183c614882b0b3a125425b83df102e269c23d806905ea191c40289bd0a4210a205ac43f0c8e269c25986550dd6206441081230f7a263c40a881f0c1e29fc555882b1436211c32389a5016a13bc470857e887f1fec416840f18da2f14614882b189626f44dd85210a3610a62a88c170f0d047e40c8821023e075c3c681291436213c10086cf121e29a453b86d91556237453f8a8d103a207c3078aa3156e237c22187fb105a103c63680790caa1bbc5e2882b1736312c4128b4b085213141ca84bd034607bc5178a3710361ef405681671496205c4d2871f12da243425988f90bd626445598643084e0f6c3578b3f0ffa2d5c46789110e0e242c5ca8713174e1c6c1f288a508ca172444c89450c8e26f44dd84d70a7220a421a80e70c5225aa214cb4b104a206408f8a1b109e0804367890f14d229dc36c8aab11ba29fc546881d103e183c5518ab711be110c3fd882d081e31b45e28c2910562e6c625842900f21bbc32a86eb16962064410811f03ae04a450d884f04021b3c4878a6914ee1b6455588dd14fe2a3440e881f0c1e2a8c55b88df08861fec416840f18da1fdc3fa8bc5185220ac5cd8c4b0912206c05688170e3e1bfc420890d14e621e455984270d5e2d5c383883f12161c4c4b685eb0c860f6c3fe89111052305c3c38c3b187a1e0c1b7877906da1dfc3c0862510720d3c2fe834d12261352214c991085221044868a7310f22acc21386af16ae1c1c41f890b0e26206c3de80ad102e2694517896d0bd6190c1ed87fd12222e545d3871b07ca229423285c91132251432389bd1376142c28885510f0e305a183c005086906e64108279097a02141c6411f9556286c4278201121e29a453b8a7f151a207440f860f15462adc46f898f086221044868a7310f22acc21386af102a1b3c36c88dd08861fec416840f18da20845e28c2910562e6c40c8c4b104a2d2c5ab8707107e242c38981b905ea047c26284b3134e206c3de8897145e25b42f5864307b61ff44888b95174e1c6c1f288a508ca172444c89450c8e26f4290851b0aa21e1c60b411f97362074534807915561fdc3fd8c6d105a103c3ca81b91436213c10086cf121e29dc36c88dd14fe2a3440f860f15462adc46f8443131e10c4420890d14e621e455984270d5e2d2c5ab8707107e242c3898825102a122440c81290caa1bbc5e28c2910560e9462586eb10361ef4517896d0bd6190c1ed87fd12222e545d3871b07ca229423285c9113225142758a2f1696209440f860f14fe2aac50d8161023e0cec2b589a70ada191c21f89bd060e11b2275c0b5134e191c4de89bb0a42146c2a88787182d02d641081f10dd6205440f882b12aa138c27884eb1026078c2f984d10dbe0f6405a84530346000414d87210e7e14e419487ef066614ac17e44258116023c04a80f310c50f6641085e50dbe06a404a41b99436213c10086cf121e29dc36c88dd14fe2a3440f860f15462adc46f8443131e10c4420890d14e621e455984270d5e2d2c5ab8707107e242c3898825102a2f1440c8c4b102e26940dc88470bd6190c1ed87fd12222e545d3871b07ca229423285c91132251440d87bd145e191a1e2c85f102d01e63fd80788373263c40a8a1b1032205c4d2884710a90656090873881d320b40d0840b112101e64008079103e03a441688210342102c478882881d320b403c881f104206841f98823103220a40ca803703ae103c448829d053621ec0744195903220a45e2882d00f2207c41081a115560fcc5408b351436213c100890f14d229dc40e8c4b102a263c24486f30862210448685ed156e237c304840f1186224414e829b10f6305c1388b85086221044868a731512208c59a8a1b109e0804367890f14ee1b6455588dd0e0630a44158b9b104a2d2c0dc861316ae30ec61e871116da0dbc3c087830a96242c434817117261c545d3819485af04ac097898110f506e66368823173620945a5861316ae1c445b6890b0e261e1c48887c9084e2acc54f8a95152e1eac0dc88690e2a1b24391871d188630cc43688a5177a) (ReplayFast.packedGroup 6 0x20840eb8123050a13143da855f037e20a2142c819105a206c1d98773102e230c023870510460a144128823006e09b41c48828892b1b142a382a28867103c41643b3966a2aac50d884f04021b3c48783b3121a29e436c88dd0e06207c53f8a8d0c662adc46f8609131e10c44b688f91566109c59e8b590e0e233c4858713008e172c24a881d14d2183c2f5864307b610cc4888b950e2e31b45e285cb1896261c5c88ba9177a229423285c911322ee45c2870a892b103c416449189221a2221fc43f102911ee3a482c10b6e1adc3f544638cb22174194443f987630f43bc877f093e17f428b849c883315e42de41ed904207b40d084f6882b29a442643419042102c1a0440d8e0a20cc17643c38ee2173a1a0c1a10a290cfe32d832909721baa176c8c30dd50b5e40c832d066205560ab884b02a90ac60f180e6853f2dac48840a18816028212fc86d0ee9097640c81d7025623da120c0b5153d046608c88368457206c51787bd08750106020849b045616ea112c625095a1342108c5f30a1d080e23c8848808f011c41241e9937a26ec4b780de808f011c1cf881a815b02b441440d782a6168406b40ad868a21bc1a04029811e00a2048c7490bed011e4008819008e20840eb80ad011220ac40e84151036048c0e587b502de1ec440f8091104a04963b6812501c620a2023c801008d04a63b885c10b7e0bf208fc5f9116e106206dc81d0faa090434f825f053e18aa048c82d0faa167a03cc7ef0fd209c2023caab104229a44c7843110822434539881d102a122403c86f9015a30a44158b9b1032195440d87bd02461fec20686e9105a31b414b8091063e1e543c5819b1052207c53f887912062acc21380471436213c100890f14ee263c2188841121a29cc2248ab711be1abc3078c170caa1b3c36c86f10886205424486f91896204c42384810afe1cbc2298a2f12da20945a5882f09a217ac5ab855109be190c383883f134a0f6c48586470ffa1c4c1e14047902e024c0f884f70be6011c48d84cb0afe116423d897b06661d242a381e9079502463fd882d015a1ba43fb87f5081a2064410881b024601e440e881509120e9406d80ad0ff620b414b8821044a1fec41680ad0dd21fdc3fa840d1032208440d8123103a205424480790df20e9404887fb105a10344108829025220743fa87f70dd21e3441487fb105a103432a8821102a122437c8819074a047c10182cd0132038c4124203892a068c14b88190246205441581e30be61f2c0b380e708c21344101854703a214e43f787e300d220443bb853b046a0ab417588248407118431288250ffe1db401780e2823f207441587f50fee1ba441484810ff620b414b86e1081a20840918655102a122437c88910fde047c415882d052e22443f7881d09021ba440a86f910261b8441084890126025c04c883105721ecc31486230e920b04108859b0652246c2298203105e134423183330a061a7c3bb83190561084640e877104ba16dc0f1823d039a0ca40f7820303a2084208fc4f70abe07bc0f881e31016246c24e84cb087e151c34f877d12f90246471882910121e8c04881a3023e0b3404c80e31049047e24a85f302ce06fc23084d10a06047c408409190322084091881d102a1224048882b105a0a5c44887ef102a1be44098489059a025c04c86fb10620cfc15c82c10c521984333833309a2151c40883190d3d089640f83f301d220a206dc81705da024c0f885e50aa6072427b85f303b2207c0d1849d05ae207440a86e90912103440b809303e217cc24e86f90996116441487fb105a06ac0d182ed052e1fdc3fa86550f1a13c406d84d706e2089440b8093104a1db446842259062240c0238837044a047427544f1902e024c44b882485af238c3d182d709ae02ea275c7490d61135e40e84890a4614942364495903a205437c8489099620943b688d101c511b6432881c837f206409181bf0fa110fe4158625120a187c2958328878724445ca8945174e1c6c1f2894885af215c4124271905a0a5c448409189ee157c0b381e3121212742d088110fb216ca023c1ab012620943b682d701c6024402387f90ffd07a61dc881f0fde047441081a90356068c14b88170126207440a86f903d20f0c10587710b9e01a4138436386c6026a212c7710a3a1e72138c8211052205c049840b0a4e207c40e88150df21fbc1388824878720a41c4824d068a23cc33b4271903e205c04982ed102a1db4071804701221fe405b820b0ffe07bc3b885d28253068447840ad900201e45cd881910421fec3fa87f7105a103c05683f303420f0c41087fb105a02b40d083f3081e31b455580790caa1bbc5e28a1b109e08044878a6914ee20745cd8819189604a41d9890d14e6112455b88df10361ef42d481eb097e131413c81cd102a078c24484cb04e21164414889105362e1460b8a2f12da16f41fd88171696263c40a884f04021b3c4878a770db223742218c291056211c3a2848b0aa22a8455984270d5e2d5c383883f0a96242c3c389110ffa0f6c32180b510990f0e4148891053a0a6c43d83c304f207ac40d43c3904220b40d0881907e60e94415882911220a7414d887b03a62e1460b8c6d155619543778bc51852286c4278201121e29a453b881d0d9e312c40a898f091210c4420890d14e6206c2a981eb098a0fec0e686eb102e))) (q (ReplayFast.packedGroup 6 0x25c04c88130e8a20a441887390c0a0a8407680db0e4e23c206dc001102a207424488db03421be4091882b02261f9c0f280da82270fcc07440ed89121be43b140ad8ff620b2040c047022a20ac023881f007a205437c88211036020420580ed103a122405681f1012617cc0894115903e1a1c40e4113902a245448d857e815b205440c831f103a1224394872b1042207c37c8123102e12b419d88130afe0cdc22988250a1e078c08988170e561ca425681ef0e0a02b2089c1cf03520e343b682a1129503b64108081007a206440d8123008e0e9440e80ed074a208404988190246102c0f881c5102a20742f981a30dd2044a076c81509122084205882b103e1fb437c881709320cec07684b5095e118c2a4859b088e197406081ef120a0842076c815103e122440b833b093220ac3f686f91042204c07681ef0252043c231833708a6209428781e31052073c3b680e281db205437c88171026207c244833b093220ac3f6865d015a15242a387090e021964231885d08a6143c40382250c0e03b2089c815103a1224415881f0fda1be424b849d0996114c23185490a5e0bf448288250c4a1dac338410f903e15242cd85ce81db18dc2d786aa815b207c40b84990fda197427985470c4a0a8c31b86c48103207c41580470fda00f440a86f91032208440d8123074a236c32a881701da0c7c3958729081e1e2c3ca87f70fea207424489150afe0cfc19b84b91236114c47081e30bfa0204268882507b2068c10286bf015a20a412280e2815b19343ff83b1015a01342e882ef0226105a056c3330d5a151c23d80ac81db206c4108047102a236c40b81f1007a19545558a1b109e0804367890f131e10c4420890d14f21b6446e881f14fe2a343198ab711be110c41587ed0df2206409183a510ba103c40e8a690912245453988791566109c35780ed074a2064023882b007a207c410881b0246205446d881703e2103c414881d122a122432a885d0fda0e2408784c5097212f40e281c90be6118c48381d9034606a40d588250a9214bc11a84f910ae0e8c1c8802911820e344548679118e0eec2ed834506d6123441b82e900a5043e40c882b103e2084091881511b6205c0f8840f10520e2440e891509121be4176882505ee00a408788150df22064410812311b6205c207881d104a00a424487fb1052022c454811503820f7a08ac8251032208409180290dbe0f6412280e2821f07142f988970f42068c0d5891b093a148403488a909ca04a446340ed96662cf44678b5912161c1c38980ed098a12e40e285f308c6241c0d188250a9214bc31b87f70fea043c3d184250b9e01a4249854d120a135c264410f903a1224297882b0a921954471823d0956176c1d889050bdd03b640f8815122a183c244882b0caa217446d89a7178a1fb453f86f9131e1ef45558c290b96312c3fd82ed0fee1fd463686fd087e305c07684cb0bfa1afc35386ab145e151c2d78171084210ec3fe8911172a043a089c46b0c2d043e5c8871717522592076c82b103e1fb422c845308c6241c2a4859b0c6e1af41e1403d807a1fec416403d822a208c40c88211036048c205803d03ae022401b8111097a06fc414403d822a208420588231032206c091882b102a00f418f8727105220741c4848901da07ac0d083410aa61ce445c85a3039a205c04b8099049a078c0ec82a101d2047449786f30a1d03b640a8819104620ac01e881d091220a41c48727063e0454410840b1036048c076803d14d2207408a88210816206c023882b0e562054244881f067615fc412839107461ca42568819104620a41c48727063e045441081230de61c1432d81130f2a2694087809304da0724163811705a1044e02385cb166a2aac50d884f0402243c4c784311082243453c8a7308922adc46f860910f22acc2138b3d119e242c411881f0c1e29fc415896d0bd6190c1ed86410fe224445ca8815108e28bc40c881b0f7a10ec5c88ba9177a1b3c36c88dd0e062d6438387130e2e1c9c625826f104903b640b81f1012617940e285f3039207640d181a9035623ec126811311fa0a8408b80ed07462092087c81f09321fb440a8489085e043c268846909b619743ab8494807b0454410840b1032206c091826703d606841a08553039e205c40e81e3102a122441186f3059a0b24287803d04c60e244144267903a099c08a88210816206440d81230ff620a4534828503e207144588824850b2cd45558a1b109e0804367890f131e10c4420890d14f21b6446e8703103e29fc5468633156e237c3048a7310f22acc2138b3d16b21c1c467890b0e26183c40a80471046206440d87bd0b96312c40b89a5108e28bc21d81750fe224445ca8b910e2e2ea45de882504df31b453f8b3510461ef45558b4b0c26112c5dc845f08ca17242228b850a9d099e023881f022a20840498823103220ac40b8815096a026404b87ed08160e9437987fb059a0b2c16487f70fea099c414883112fe0e3431d826f104904562198819022a208440d828503d6048c0d0840f04f110ce3fd882c822b10cc3fd8115103910ce3fd882c822b0a1441081a1008e205446d88170de6206c41188190246122420785530dbe168c040808f0116076401e8825074620a41fd824510460e2445488b902290ece25b84b906510a163fd84331032206c1d98823006e) (q (ReplayFast.packedGroup 6 0xbac24ec23311a5036e21884a3146e25cc53a847301b6207224dc81705e2024c3d040818916020205ec817018a02f208fca81023d05660ac8c3a82ab055440c449790fe1a341f786b083172904521881b0fa6062a24ac06909d202da246c2ff0665063e0c784f486a315d42b9865e84530d6411483508533205437c845d09910a4e175804300920a6442d428b85260a2a0e6c475039901ee03d86688887189444a4295852a110a032c065036112062a5871488fb040c195447b8f8a1654199447783ce1dba235c56f03fb07f421243838d061c141c144698ed2208a22dca2f146d115e365845687eb0fd411988d4882304e420883748317062c19544578d8e0a8c22d845688c722644ad8bb881ff115412840f181e203fc1bc445f865611bc021827e86430c8441143b58b160f021b3c36707690ef6324897280eb20ac1f7807483ef205c02581f70779115e2c784f488a7126415186370fda1b12225c44d065110fe1f5883681c3038402a41fd9046231434780b10baa07f220bc3eb05e506c640f83f1021606c21e2c81f07e219f21c1c6ef0baa1baa093c383024d004e41583ef002502ae05480ab04fd0d2e415810506b60d2a1dec81705ea0f1208bc117187509de021828704ed0e5e411845d0f5e196432f42cf85d60b3a142ca9f050900f6400803c808f12c4023434f8032005c00d834e86e72534088c8ed0c1e2072071c81d0bfe038a01ec03d06e61a34207882c81c7183c476403d903600f41cf8824807b2aac40c881b0f7a286c20b856912e6207c53f884f040229e4546863312ea00f44b685a512a21abc1cb8b3f119e002c36c833f16b21c1c177881d0c1e29a4517868d18da20b43418b9b118a24cc6258821024620ac61480e3007a1b941de40e390462ccc14f82cd174e1c6c1f28829182e10f42258bc50dce209442b80e3102a1224088809303e210fc3b684f68223263c40a88191042048c55587bd1436205c4d28765108e10ec097845f10da30cc399871d18861544214882f0e82060c23082b081c72084088876d01c5112e599829f059a1a0c5cd8ba70e360f9421e8c2910561a3463688a510da172461988990e6626243418b9b187630f43c1836f10d22ee45d18b85171d0ef6555881910361ef450d84170ad225cc40f8a7f109e080453c8a8d0c6625d401e896d0b4a25443578397167e233c00586d9067e2d6438382ef103a29a4517893318962f14614882b103e183c3468c6d105a1a0c5cd8819103620840918aab0f7a29fc50d8829182e20943098453102a263c2448b4b08562d4c16683bd174e30ec61e871b07ca1e043c186c9114a05c42e48899025e261c32389a7134a12cc312802903e20844225892888a7215c40c83891042097422981ab09f2038a01ec933103600f41cf882488a720644b48820882f2084059841703e22692071c47d01c5112e0d481ab09f2038a05ac1e303ae02d4126444384a6252a21fc82109ee12f407181e303ae17a440a8489047910de41081ab011613da1a6c09b069a22ea21ac951086729cc43c442b904a2d2c3098976872f29fc1cb881e884f123c2a04113971e044a05ac4891029020630a80b50101109611084770ac910865dc845e827f04bc22f407f80fe04fa20ec6af16ad0e065dd845e86c70d8c45d41a5903e0fcc0d2864e82331dc425540fd81fa046217ec2fd0701105e4108431097e1ed44c7441590f22542209c9bd086a26ea1fdc48709261a221e4c89307910fe6059855687ef2db416343dd852e0f721efc82102462112072c9bd01ca26ea0e7c1ef039d0f761f783c6872f2074534860f12b90dce1b9839687b72ccc14f43d98852310a1e1cba917790a7e320829f169619121ddc6ef11ca229c34043b19752239a1cbc825007a0e7c40d40138026003c4334087810e09641ee4379802a004c43143458352004c1cb43418ca205942e3433f8de2110a19dc8dd08850c7e3788702860f237438142fd8a5a10da177c90b0e250b364858b94858f242c5c942018402243a142cab911bd09be526890c84db0fdc41587ef07f2207a133c3fb0a4d05460a88814808f011c410426388ae2052126c91b102909062628930847b242440a422583c222f2111c68f0901065618b81948423127440a4205846a1072097c945104d00a6097802883cb10541ed41cd8afe118a0dac3c10bce1df41bc416f937a26ec18380de82b3247c61e41298c8a1acc5c84125844619e201ec8010079047e42683da823b251c61d41178ef230f208ac1b100ae06d2089cba90f3503b661d8c3d0efe30f42a885170ef217d206dc2410b49020629b8426808f166408f403d808e206440d803d0102036c089882103d6075c09181590ee603b425e41138ff620b206dc047103e036c343881c81db205c26280ac81b720ac0238819104202040eb803d1036048c3b9881701b6207c24c87ed09861314260857f0f96103c23181cb0a92068c21540db807a011c40c808110361dcc40b8821024602b4205811101121ed40b78125104902b6377870505d902060568821103602040f588151032048c02381a101b612d40e2840b11b6209442b841281b72064023881b007a020441081a102460e9406d87fb081e154c045808f10520fec41880150809036e41081a103d6205437c8819024620ac40b88db0816073c2a9881d03c6) (ReplayFast.packedGroup 6 0x20f4163459b95120fb22cccb3f1696255c5a98b8f059a2ea438d843d177a2efc2e58b9b1745163e41583090bc116360c1804300a914ae0cb8a6b095d0fd640c852b07e90926187824880c3207c23780610505161e410840b0ad1160e40a876b090613222bcc3fb0b1a15622bac8ed032607922b9c1ef0c1a07122b6c6910d1a0f1a2a6c54d104d01ce1cf80728ad7208403e85f089f720542dc84fb0e9e0842097cb9b025d12761f7849c89d722ec41186131049026e04d882487cf06ec177428187f219fa132c2c703772d2c5a941b3805a0c8a030c06107ce06ec0d9421790460a0410b82648823095c1cc8410860b208c2ea847d0651037606e830488c320b41f984ea886310241878374818f068428a40af902e031c057442f88c210ba137c43104de28bc1d745699042024c0f881c487db29a41f6881c8a1b19fc51783f887db192c286860f150219fa094c12917450f8e1f183ed050501ce40d804b03e201ca2b2c817134a211c2ad456192e6192405942bd8cfe192426342b78e6e0adc15e88828a7b0ebc33f43ff80960ffa29bc82308ba1bdc3264243842e090a142ca89050902ce059826f145e0fe21dbc4a312c60edc50c433b8016134436c819706750e4e22f8392858f2dbc16342cd96de0b32177cb6f05dd14965b682cc89d31abc27445238d5e2d62288c60909d1143655089508403080453b44d1840229e2005c2010015131e31885ea894718c453a4431886215a21fec431094502ce0598568804f009c40d4031824600c21d6c875104a0ff408487b886fb0eb4416424984920df206dc4f90a49020606d8080892714f441543df87be208223ec50d10450916122852284970c5c28841218fce11f2016c24b005903be09080ee8917124c29b43bb89a220520b2c653077505860b08164801f04d4007433b92ea0cea22fc0b30945065e40f8a7f0c1e117a0c9c4cd00361654263415b8712056a023c8210c1a011a0c8c1970322064c15d40ef821203ba088c48b0221157e40a881d0c0212243a688f509f5097e60b87170d92223412f45578b0e2062096c2c50239047e1bf812d06e90446088811e8a9b1c2c2e2453d87de160a29dc92d105914de24385db0d9a1a221dbc7bd10350e6e26284bb038907e60fc84f085f30be41cd83b6805f0c8c01784be8a5f092409c837c89a31a54268452d975e1b4c5d8452b90461be41c34527969620942748711127a18221fec82505d60ff222dc45b12e514563fd882c875b069c1d644f18746105a03bc0771035054e0a98818804b0054008882d0636108a011c025004513a63838b4b16ad10ce17a8067045a13a21d7c4310aad0ace08583ae818b031402f80c281b32084555843312a102a605480d90565121651b897287bf06841ef4387904611741c3401390560e7c009445f951a2a8a1e2c489115d008e011827282ef13c40bb41b18b2a14520bec6f309121352081c82d07ba0fbc41383c70de6235c17640eb81d6117a03bc10302fe05e202bc043030605f2013c81f0216009c1e281b100ae01da0a9c0350306054a1d7c81b073e0eba0c3c1870b1a206216ac48505a9131e46484c70a79143637c850c87eb0fd419944f38666086433a449190ee209a1bec37d07320dd21dac81b030613ca109c82b0e7a0cbc11841258426049216ac4fd0d9a12420a8c2d502a2208a0ccc4d3076900c6195873700620662032c065103d148626685208a4b20c419184710a4708544a54299902a1d7c300848911560a62290c60f0a7a207c00188c90655132e26589350cb90fee29a856085471dc415183fb06651476243868887771ca41dd447d905a09b43f683cf0342207a0bdc4930d9a1b12016c085005a11f20bcc81b02f2215c0bd45158f8a24940c5443383422074534843280ef01dc082832a8a2306a447f40af807e02ba26fc7490f9a1ac21e4c82d071a0f220adc17f01ea056a1e6c821101a154a128c1e303ae09421e4c82d07920f32258c51702b110be2178822887f0f8421f4239903203d40bf8154843708e410d85cc892b077c0d7883b0826205a22bc1e30bf2157a16fc8270dea0b7a0fec1fd104d110622b881880e301c440d438b8baa0e2a040c0811039036e22080da88fb004425844698882137a1fac469103102d637780b482cb059423e40f1873e0fd2007c00f01e1049e124812684ef09dc41243dd87ba20b21ddc68510b90de60078378874b0e943df420f848a083a02cc29d0356020c02c434583de125212cc2590f210d060078344829f053c1a041d3904206840e9401b8036005c0c54151894a078c0a8425f9052305c12f427d8776209a03bc179004e01da13dc82504f6215c13e450b861e1d8223ec81903ea1ebc23e44f3808612a2278c81b03e218fa23ec531108506de40b82f10096014a0c7c183031d011e023882080e316c40bc804308f901b6038806d036d009e0bc8027075d0b76412839f00960f2c16e420f845e083a275c82d052e03a2274c015002211c41f982ac89cb205437b8812845320ac114832a89bf036c4a844d7977622620bbc81b0e6e0cac08281768997207c306865c8797222c13a431d905a0fbc18e83ca8987078c0eb84ca898320840eb85e2897f0c8c27c84b1901a2272257ca730bda2a3c31944ad902a122437984a487170ca4419872c82af0e2c3d78156893f))))) (q (q (q (ReplayFast.packedGroup 6 0x28643b989a48557139c276854084e716bc13742619896170a0fbcbb10a861a643ef41b1861220a2027c65b009d06261c8818906cd029640c85350b0a1fd43fb858b0149066605f865b03ea013a066c81f0a8e03040d184ca8197207c26288330f96152432e40c984c2208a057c60b0c2220e2053c8190f5e1fd40cc406388ce018a051c82310321ebc3d481e303ba0ccc212820d0c4607d2043c2550ec101ee07283710a2501ae08684ca803f255c4b8801f11d9006650c884f058e0fdc06c80190362116a031c3e90ac1013e419844a8083103c400881710522094410807d0ff607c418d80630ce2032406584f1017a010425e80a3009e0e6412a830f06ea01ec1bd84711205013e40088170ee6209c41281f7103e134c410807d03e2010425e8279182e2ccc55589a7143202cc5348a73082a2cf43078a7f107619c40538991098e23b41ed845f09a2065c4ba8523080e013c5e2833b0a220f9c06280af105204743fd80cd189601ac625860f134e205c41d84c711da208c59987fb0b96122c38b8363182e1b245a5893b03d101ae5cd82cd0376229423283d70a9a100417e83930b86310c0998c29073e0c241ac823307de0d4c5c28105171e24ac4a9404190022aac4d3845f102e1dcc50c80b3104a07dc19d84d1032e25d42698b330a22208403e81f114d229cc20a8b3d0a460f9c05e84f1018a02bc4138829023a1fec18d80630ce2032417a804b027204dc4068c4b106211c41168903182e010441288011042205c03e81f10636018c406822d017a04dc23887731032021c41384d3104620a441884f10caa1bbc0fb87fb0ce2032417a80cb00960aac34183c70d62068c3a488b305f20e4403582750e1a1d1a020cb9b059a010411687b905a60e441394041978a1b245a5851d05ea012c1cf835907de0d4c13a810500811476614872305d210042d082fd0726170c6218133114a2e14163896100b5134e207880110422094016881700fa07c418d8063017a036c41440bd904204d40d48278814b20641e085fb09a61612043c8251002205c41081f100fa02bc05e882880ff24ec0f4404f8352205c02581f100fa0bc404382a1009e225c052807e868f1a8c28e42e9883a2cf41668b530d9225c439181bb0b5104a64768129113505ae2ec89428197205c03e82e90196225a0b4c16902d60d1a04dc0b314e6207c53f84150c1e131c04d43d7982e0f5a0dac93f036a20e205ec82b073e205c0ad82f5017a0d622dacc1709461ad436484d707ad0aae40b82f50556177a2d8c3b1072516be32484848b4f0e4c450887288831004220456187260bf2143c00f03650986019828704c10ace059864905650f5e60e83d68aaf1c5402d86c90ac111062d382fc8333206422085350332155a2d4c401114a14fe29f82fc8b4f170c1c9453f8f0a0e4a1ebcc17105214fc3eb85c307260bf41eb85a58e6215342998c288b3f307429f4445977211122cdc735188115162a287248acf151461a454d90da1c9229fc86d186914665d48bbe89472e9c38c4473974e2efa005c00b0db510b636a86da884f002c36c440198da1ae21f4cc6d0d810e4e636853e85170a2c412436190fa206a013c39f004d0d7e2b38400841b0834411403180622062010c12300410196032881a8697109c40f40b9817220b2039c0731035092e1428472825704ac125402d801a00b218fc59f10490a1613784a2841b1ebc106425f98da207c3078a7f00161b6c2688197063e1c442a5825f07ee23a41428a6914e50d16415839f06950be640f87ed06890ace1c98972851710b413a8619051507ee1b0835f01bd069e1f481fb05f104f640f87e50bb901ee025813d04b601ea013c81f0566009c02481a68a2f06a40774285903e29fc3078284896312c428c851683d3305c636882d17222ea45de88a510da07a460e8899170a1532062c2f5009603121ffc06307fd123609c839904b610c2226c655104614bc41243bd932209ba1b0c0df06c20392191c4691679064e15d844e811b0ff451b83bd0ab6064c046431b87fe205a032c0131056207c33581eb03420c6c3f980650645100641187af089a12321f2c02d01b506ee5cd81ba81e30d6407841bb87ca06ec5d342cd97361c645d38b850a3d06ee0dd82cc81c724ec00b896081a329fc40f895712e2034407181af0b350e86416840107aa02e20f4c40f0741007e00c801f03d111be51783ae807f00fc2ac432b88de1634195442b832a11c20adc82b06120c2a04dc8ed167e10aa010c1d7006e056a00fc021003e026a2d0c173033a13aa00cc1df03c213aa00bc0170032026a1dec3bd04dd101e59983db0c820b321a2c407068a0302097c12f1131166e00e836283d307a426344278bb6109a2b0c8a5083f31b43bd43cb904a0bdc1e5841e8503206450c87c50501106621780e687db10641f6415782ae25aa285ca370ac1101e40f87ed03a10a26540859a8327128c3248962816f095c203850a811b2a240c9404f902e0bc43dc808d009e02da068c82512e2255c14480d086970d2c114459f883a0b1a0c9c64b03260fb228fcb3d0a3d166e4b1859a8b3b258c20c40d182e2038a05cc3ef06121ac202fc81700be034405c451f8a460992173cc6d04be2e1413240cf902e017c06782e701710b76412823305ea0b7228bc5171112147c0ac42c787ee) (ReplayFast.packedGroup 6 0x8040cb881f0c1e29fc0058aab12ea0cfc293882502260104111801910a60cdc5c2854b1042072c0eb8a1903aa076c0f180a1178a037c61481f5017e20cc3fb8b4b18961ebc22a81dd145e2e6c3fa8c17000a305c020881f04460e2c02686ef0a86200455583670402065c4ba882101422f14419801903be121c24a809b0cae1a4444883eb07c20a0c480899104de29cc20a831f0aae10a42ae8033031e0382002c5510666155c002831f00fe10d2035c0411002208406d880d00d60de204dc81f091e183c53f86ff09ba13bc1e8817d134a165c4c8809b08d2191c5c7831f0e160f0c21085b48227207c41380190082200441081a90552043408481130002186a089c8230dde1ebc41081ab0346207c05f82230cb60424000868b0e52188c0a7861f101a197c3b8811310461bbc40f873f0f96078c255835111c61d6c3ac844682270ccc2a3816b03c615dc2aa875911c5043641186ef0f5e02fc111865b0ece0662084c8230dde1ebc0d581a3103e02fc111865b03ea214c1c5833707560bfc1c6883104321dc414a80ff0666151c15586570d361a741d340ff903e123c39f87cf09b60d1a06fc3ef073e08cc18484230682042444f83ce818b1ebc0fa80ff10a5028e1c98a730b8610546218269022604ca027c3a3009d01fe2858485134a062c0f880c480331fec00c405184de0c6c159401980322004410840f00fe07ac05e8279026e11c4028407f90020d9c53f881f0c1e002c00c882b081e00945c2882707de2aac4108051053a203413c81f103e6079c4d28829061229a41e7820107a60f540cb888712ea0cfc0518a19016629cc20a84e90a962094009839f0366056c2388b33065a147c2468c4b169601fa051c8210a2e25e203fc80115560d9c415882914d208040cb897511d20fbc2c785330612305c14b8bc5103e183c53f8c2b008202cc5398415167a0ba45a982a511b6172c4b8859313221c5c0fd84c70d9223b403f4051803220ac20783ef112220a2027c1f305e500663fd88011042068453483670402065c40f860f14fe10b45558975067e20a441282a91666144444088230caa20ac1cf815b06aa0d7418483ef03fe0434119835700ea013c2998c170352068c6158041104e1bbc5c2854b02ba084c5a588e900320a6c238861b00921e5c3ca8c4b00a22ccc41188210342207c0d181e303ae05ac106834d07ee0462028c1b90f96057c1a58a2f1482121406c851f167a014429a816b07f6175c2bd858b143204f2028c82b104222045c28b330a3e2d2c5e2882302b60c2403a82330a6630ac1a6820905d22864153828b0e8e15bc19040198346200441081a1103e20ac4148309104e22041f786b10e922aac53483670402065c4ba882505522ccc5a588e904660e7c1ab815b06aa0104411865502ba084c5e2860f14fe10b419f8511170a152c37782230f5e0d742c7807501be07fc086804f03521e5c3ca8c4b014615ac02889a5098a186c00081dd173607dc3e285d902d6106c1fd8601145e15ec2c5899114320064191813c83ef207c3e78b33104620a4415834d11960d7c12f8329056614c41e2899083bb1a0c05640a38346068440f87cf170a208c37787af166622040f181d7014607741fa820d14321a0c0fb834d132209bc5cd825e842720840d581a911020fbc044829705d61ee43a5839d05a5057641081a114d208040cb881f0c1e29fc2168aab12ea0cfc5998511105220ac5c2854b10460e7c0ad835d06120fbc0ff810d00ea305c0d581a9034604e40918137101a05746258a1908e20c741098a2f14821d24129848501b2147c59e8523169608242ec841b07f6162c09ecbc5105220ac4108881170a14cc60b81a1103e068c61587f50fee0c3438b82e7078e2e6c33d849902790826415853318560d3446583e8840b0ddc1bd82e305a505a615d83710619046641081a1103e068c0f181d702d628642a183e881f3156c33f404f9052200441081a1103e068c02088270446013c45a856303ea196c41282a910461bbc0a7862306a20824190865f05f615dc08c404f8ff6010441388011042068440f8223104a068c415882906120fbc0ff810d099e196c15488230f5e1bbc1cf815b06ba08cc0d4836701f220a4415882111022e140d08a690402065c40f860f14fe10b45558975067e2ccc288854b169623a441186ef0f5e088c0d1810d099e196c18481ab03520fbc09c8137101a05a40ae8c4b11c611c418e80010fea1fdc1d68a2f14821d241948833009e2f1424287cf08aa0bfc1c1835f01b217bc3b88b9b08362cf4188830d05cd03e607c8749077e1f3c1f28051098a070c30d800106520e2c1af804d0af103e6414882b100220844408041104e068440f8223104a068c18483ef03fe0434267865b0552208c3d786ef035202e424b829b08e2186c19b87f70652053c311827d0642197c18186bb00720814451862d04b61f0c4718311074901461ea882b073e056c1aa830904660d5c1f781ff10421d2c25e81f302da11dc1728275051a0a3c07c80fd068a14dc02882b487cb208c37787af03c6075c0ee820d08d50aa60d581a907c90a9615282a9175e2e6c17343e98e2e0f1e4108881178a1b24391840105fa0e4c2e18c430266229402d83c317362e3c46d897113222d4c13780d916790dd65c785b105f90d9e427845f0637)) (q (ReplayFast.packedGroup 6 0x10545398a2f0a15013600c8827000a001c60b81af0aa21f144008aab06ce20940898821005a29a4100819712ea037c61480a1178a207c394868b017e0104111865b0c421dc45a58c4b0396078c5c2816b00aa200441081d703c6207c2a387290d161fdc38284990fda033431c85cd02761b14354860b0632013405240559736015418f841514e628bc242405590020d9c1008197103e183c53f800b155625d419f85270a9620840e581d703c61f142ab84a3057e1b24391840105fa0e4c2e18c43026622942398ba3171e015450c881f0c1e29fc400836715562084517807f14e610544ab88ed0cfe0a041d789a5132207c41c7893880ab09a420a8a73145e1212026c6c70f11001e4008367104a044c410802d14d208040cb881f0c1e29fc0058aab12ea0cfc29380df185202845e28019104e0014394868b017e0104111865b0c4200045a58c4b0a860ccc2478c17009a2e6c02a807d0106186c4d288310f662e142a58007066203cc61d8a190aae02cc21a831e80ab209c00c80050e521a2c40f80bf0082088c32d86210666121c4008aab06ce2094089882114d208040cb89750c262d2c0e581e303ae2e1450c8055063e0fdc20a88e914e62cd413786ef0c4609f44c882370966117426a405590020d9c4128113104200b45348201032e207c3078a7f00162aac4ba833f0a4e2e142a580410032209c00287290d1602fc111865b0c420ccc0268b9b182e150c06f8c2901422f146258557013630f461d877f022e1ca4345881f0c46053c13e87510ea61fd436880af0435013634587050fda18e40bd4005904a044c00c881f017e209c02082231696312c40083670c1e29fc0058aab104220cc0fa8853066e037c6148a69000a08044118b33032e1ebc22a830712ea28bc29388e9182e01340d787c504a2154424281cb14e6022420a8bc503ba2cf45cd83e7170a0ba41638016809b006440f8801104a044c41380410446214c19b8005017e196c41186ef182e1ebc17f877116962ccc555836714d208040cb897511d2183c53f800b060e149c51784550bde0eac0fa838b1042037c61488331896150c1af80ff009a022403e8bc503ba26945cd850b14e62e1420a854b058e2cf4166805b0aae2d4c36488a5085201541eb404d890e150c60b87f510022aac1b38a690402065c4ba88e90dde010440f87f70c1e29fc41081cb03c6075c0ed81d509ea240450c85810626264413783af0b5a29cc20a8b3d07ce2d4c02686ef10321ebc34180a70b0216ac339404d97360b34019805b087a00545e286e504e20fac1f0888712e22e141608b8f0cce2e8c2c884210cfe0f5c476804c802f005c4b0855680ab005c231404d92821112019cb8504c9005660b855700b610a4452801b002e0f5c33f8971025100164008821104a02845e28113103e209c02082230032214c19b80df18521fdc5a58c4b06ce183c53f800b155629a4100819712ea0cfc293800500fa218404189a501b620c409a80bd0f6607cc0f38b8507aa0f4c2a58283002a01340d78551182e03345cd85570c4e2484296896105760e14021803306e20e440c684a70f4e01541978331013a21c406280c8809b2004555804106ce2d2c40f882704460064429882514d22084002807d134a044c19b8b85002a08040cb860f14fe002c4ba833f0a4e152c0508bc501be30a4625854300d601044008821103e209c111801910a60cdc41280050106036c007816f0a860d9c5348201032e183c53f800b155625d419f8527022620c45c2854b0f661d2403e89a501422f1406f8c29017e20cc3fb8b4b1896123c2438c17000e03dc19880f30b6630ec50c86010c0602cc4c88a73098e1054476841d063e16642ab8b9b03ba0132035c5510666046460b806a819b207c24c87ed019901ae5cd8556802b08040cb8975063e10545398a2f0a15001e400882101b602f40f381f310621ecc1ea83d305062e1409a801515560d9c100819712ea02845e280df1852207c1bc806b02da057c3f68a2f14822e6c2428a73082a0c7c2ab84290aba00cc070400590020d9c5348201032e207c3078a7f00162aac4ba833f0a4e208441280a1178a184c08988270082088c00c8853066e037c61487f71696312c05f81cb03c6075c5c28a190a9600140d785d9018a154459a88e907ee305c09e87ad0f4a001c40f85470fee1a0c24c87ed081a1974376860b0369001e5cd82e90aae1054313852d061a29cc0578007077904f629a8bc5044607d405f87f7189616143fa85890b160c342ab8b9b0d061fb40da86ed08190016400836714d208040cb881f0c1e29fc0058aab12ea0cfc29388250226209c02082230032214c19b8b850a9620840508bc50c26037c6148b4b1896150c0028b3511d20fdc09e88250c26044c40f88270082088c00c8853066e2e145a5880115560d9c5348201032e25d40028b3511d20fdc41080a101be30a404d413d8aa20ccc08c8b9b0aae305a08cc7050d06114a04dc8270a8620041b38201032e207c3078a7f00162aac4ba833f0a4e152c38b8bc5182e1b240208821104a044c0e581d7143200643fb8c4b0fea01345cd805b0aae229461d8c3d07ae0db444d8ba3171e09a420a8a2f00fe29ca026c1df0a862f1440f88db05462644284850704de05645398723082a10041348374800b209c2a1880106ce) (q (ReplayFast.packedGroup 6 0xd9c268819712ea00cc5998b3d0a4613040f9874b00f60f544438b8507ee2d2c5a98971171e1ef400c8519114a0ee460b8043035206ac0438c4b067614441f3834f04660054495871711361b241eb40559852015203dc8010006209448188271032208409183950dde01ac5e28b4b034601040eb83df103e1f2c260804d0e7e06a40d5808718962aac1b38a1b0ee62694059833b09a2065c4ba8033166614445348a73082a2cf429183e70f7a1ac413681d109d6305c0598a73082a2cf42918b5312e2149405c8c29170a2e3c00c8519114a0152035c821103213040f98123072a1d2c0eb876d04b20bac16981c7030a0a5411680e7043209ec386866e80ab04cc01c82c50b9622841744051903e1a0c05681650932032a026c82b07de08cc05c81ff0b26057c16b40439032075c091803d037e059c10c833902ad00e638b889b0d9230743988c2f188a1102019c8251002208401680030072020c01988288073200441080031032048c1ca82a9105100ce12e80da80371c5c3648723016629cc20a87bd0aae016c62588a5024e04cc5998c43167a018c5a98c3f12e230bc5c78c1d1136006640f860f14fe1c2c49d850d11d90056082835b06a5002641583ef1032075c091834f0a2e0d64118861a800f186c0e340039002000c4148821034207ac20787fb04f204dc1f98821034207ac05e84711121000e41487fb0005001636880ae800720041b3881f0c1e29fc0058019017e209c0208aab10422094001813908120e6418782490fee29a422688231666043410087af0dde0c1c0cb8b4b12ea149c00380010d16188c0b283210cbe2e6c3fa8039182e00241c682790f6607cc0f3874907aa0f4c00281fd052224844b082bb02d2151c1bd85890f4e0da41fd400590022084204830f089a04e41248005178a2ccc555836714d208040cb897511d200641c680df04f21ecc61481e7170a1d241e9854b03fa088444387150f8a15441fb86c90e46016c45281331886018c61f8c2f183a226c5d18b8f12e22d4c59e841514e628bc2424007900220940018005178a010400c8827103e208420481390492208c5a58b3315560d9c5348201032e25d4474860f14fe002c18385270dde1ebc086830f089a1fdc11180bf1066214c08481dd066e0eac22a82ff04f21ecc60b8b9b01be28bc0f881f303ce2e143a483d507a630a44d2854b110e142c1fb8a73094610543648b3d16a625c40dd8b8f114a2e8c0998731000e2ec4313852d0a860aec352853506e2129c2d94007910e207c3078a7f113630743eb8c2f00c630fc2cd8c3b187a18bc08b85510852157422787830efe0394243801b06ca1ad42538901127626440034009810a096c451400781f223b2002c30f1042102409c8089052e095c208874b120608141f581f30011000e2078b4b189620944008367103e183c53f800b104e00640208aab1042088c0898005033a05cc0cf85a10b2a06640868413000200b405080df178a30a45348201032e25d419f8527182e000c03e8083098a186c4188287017a1ecc43481ef03e6079c5c283d507a6152c0198007170a200455583670402065c4ba868b063e0fdc20a88e914e62cd4028862305722642003c55700862e6a001c80106ce20840168a690402065c40f860f14fe002c5558975067e149c06f8c2901422f14020819f033a104c00181731696072c0ed81d5170a152c00a8baf1762248449582c3001e11c444883eb000e10fa00ac04d104207540ed802d187630f431788a106d6016406d80bd03e611dc16d8283002901360268201032e25d418f841514e628bc242404d8e2e155c3648b9b0e46236c0b2840113220bf402880a280871c1416c4033850618bc450855d05b6005612782e501b9001e14183850311001641281130032207c05f88270082088c32d87f71696312c40083670c1e29fc0058aab104200140008729000e208c59987af0dde0594311814f060e2e6c1cb865f132200540d787c50aa2305c01985470eba1d543cf857107f500ce614803301120214041861b178a20c405e87f514d21ecc0f981e704022e141ea83d3032e221c4ba871111d2152c1fb82e90aae10543138a7300f60142019cb9b10020d9c40f860f14fe002c5558b33060e2d2c41081cb14d2075c0ed81d5040228640cb8a2f04de0ebc4ba8a730cfe149c474841511da2cf44ab840707ce06ec251843d083e22945e2827107d60f84443893b027d0056413881f0082088c00388230dde006405f80050c460e5c4c8872902ca2e6c32d880106ce183c53f800b15562ccc183868b0c42000441281131696312c410854308260ccc028848709a202440cb8c170f6625d40d883170a4e23a4614861b145e072c53481d703b607545398a19082a0ebc59e83e716a61c54019805b087a00545e2827107d60f844438971170a305c5c78ba308420f5c09984450e621ad4200893b05fa23b41c9867f0b86006c1ec4007803200143948001104a044c40f80bf104e0104111865b0fee2d2c625880106ce183c53f800b1556208401680a101be2f146148a690402065c4ba833f0a4e001c0d785350aa2305c026807d0106131430d89a51062203405e87b3019a07cc0f38b850e920f545cd854b00aa1a2c5d886270a5a258415d804306e20e4425385b30d4a1a8430e86eb046a0f2a02ac557063e) (ReplayFast.packedGroup 6 0x188c31a801f010e205a00fc8150dee12cc37584fb05ee008c22b4005800a207403f8826800b20a44108461103a1ba43728823011220ac00280311035001640d840f011220ac40f882904e22e145558b33131e0ff441186e9103a209c3af8a1b04de13442138307032e25d4288854b169623a440a87f70fea1b8460b8c29189620843de81230b0e205c4d28439108e13941db8415000a28bc00f4031903e1fb440a882709121bdc11286931042048c2c3881709ca12643b882d5021e1d8c0e68547016a073c32e401f96962ccc59e8b53134a2e6c53f881f104a208c4c7881506e603442cc81bb171e1c8c5d18401003e14fa002c817091230ec61e81170aa212c43bf85db10161d0c0028688803f2e6c03540179736305c4148b4b104a2ccc4118b3d002e007c5a980308113103c414830907b901fe40a88190c02208c22e86f700f61224126807e809f30a40978c1d0fae30bc0318c3f009e1992003c123000d021e04a81f109ed021630084890f660ae43a486230f6e16ca03fc07f1045020e49f867280ff20640b0845d0f5e0c1203ec1bb087a04fc20f401b9736006a03dc81508fe14a2037c38702e101ae09f80e30841005e17485a1170a209c5cd82e90a3e005a02ec815102e211c4d2898f14e60acc40d40398c4a1df401c4059931e269401082bc807325f4312401b971e06ec5d18c291056305c41488a502661cc400d803880ab026430282a1041d014609182470092026402e404f8c5e064a026c8230ca611f2022c8a507ad010e01e84a8805730ec61e862f023a0dac069802a8083051c0224031987630f44b8836f006100de2048036807f205c0f8808b07fd00de187852e8067080421340318f060d32016c1190c4900ae06a88368033263c40a8817134a0062010c98f0aca205200ec9bd1376007428d8362803f305c4148827170a0c7c5c784a317461b2428c88a507ae04cc44d873100372ebc5d882c508021b742d382fc8033211c21d400f983e159a006c4fd0421002640b81f1036d001e0c181f1007d000e00187fb1059000e4008821000620640eb8007081e0f7a003c829104e003c411880106ce000c50d88190ee6269405984d1084e2aac5998307032e25d4288881f0c1e29fc004882103ae048c3de8041069e0c2441587fb001a05fc4958a2f07f2258c20a8b3d0a460f9c00c8bc5000e207c3f68050800f2e6c2078821062e0c541848c29061e312c40c81d702461ef4555800714d219fc60b88ed080e155c61d8325064e1f7200cc801000620644108009062e0c54091840b000e0964412400d90022084001881900120c5c18a861b0246075c00c800d081e071a00cc81901ce00ac418400f9052200400188191042048c0048317062a01bc19388251042206430d84c103e6075c091803701ce0e24010802d0366001c02c840300620adc11382428013103c4008003103220840eb83df103e209c09180410012195441182230cb620941a4802d08e2001c1228828800f001c41040099052002441188011042000c40c81d704ba2094154802d0396020c06d40098ff620a44008aab06ce000c50d88190ee62694059882103ae0f7c19d84d1032e25d40198b330a2200245c2854b02460a6c0dc81e703e6209c14b8bc500820d3c5348a73082a147c00c861b098a070c0078517025607743d98825169624ac614815f17360f541e982d7110e305c61d801a803300cc599880115560d9c0018a1b10321dcc4d280b309a220840eb83df032e25d40048b8514d229cc20a851f167a048c1a7833b0a22152c14d81b9052e2f1414e8827103e183c53f87bd00820e540e383bf0056039c0df817f02be24ac517871707f219fc47683db171e0f0c4528465104a01342498c4b07ae226c5d18b9b02420142004c829104a200455583670006286c40c8773134a02cc41081d707be0cec268819712ea00cc5998511103e183c53f8827024601041a7890314d229cc20a8b3d0a460f9c0218089010a020c5e284c503ba2e6c166800907aa2e140268c4b16962d4c60b80190d92013c29d822d003e06ec5c788a517460f5c44d82c512c224ac08e85a104720ba419a8c29007a005200fca1b103225c400f88851322220c04f80e68033305c55580b314e6105459e8b53170a0f5416685231042048c3de83ef07d60ee461485a3110e25c40dd8b8f114a006423283d705d204b444d404d90422064091837f010e02f409580f302be0552004c8011042000c413882500662ccc555881903ae0f7c50d8773134a02cc5348a73082a2cf41b384d1032e25d4291833b0a220f9c0218041011213140ee8b9b00122f140418123069e1ecc05c81a91852021c6258b4b16a6305c0268b85058d013602a8baf17620b1436e811d0099015605c8c2900b6155c45284290266168401c897117462e145c7404d86c60ba2004c089178a020c40c80130012021c1628c4b05cd010e4008aab06ce000c50d88190ee62694059882103ae0f7c19d84d1032e25d40198b330a2229a45398415167a148c1f38903104a207c41381230f7a01043a584c1072a1f2c0f981a3035206ac37780871896013439f8b4b16a601ac5e2807b07aa221c5c2897107ee2e3c60b80190a32229402a88010006209448188271032208409183950dde01ac5e28aab03ae0f7c50d8773134a02cc5348a73082a)))) (q (q (ReplayFast.packedGroup 6 0xf9c53488811052207440f860f14fe013c62587bd102a209c24488230df2068c32a8009105630a43fd800d0b961a4c3f68073182e205c4d3849b03e2024c178804b05f201a42f981b700d6093433f81cd11da043c1ed84071696176c38b88a106c624ec5c883c3087a1c8c20082fd0726170c621813308422e14385400d904e207c027800910561fec61488210a2a208c4148655000a1db4555881b131e0ff4517827309a214ac4ba80d916662cf42918427060e14441f38a690356220453f8c4b02460b341758297182e00640f88093009619dc27881c90bca046c020881d000a2204049881503e217cc41188270fea207c24486f9034612cc3fb850f0eca0034256802309c2140c26c8501062a14e423684f30529010605d80fb05be0d84170890307c2087c41883151146051c0a684a9007a02a410e401997362054411881d0fea1fec307881b0f7a28bc37c8b33102e016414c84b30fee23b450d803107b6006403e40238eda06a430288d1071900264108515105200143b6881b0246209c1cf83090082008c039881703e2024c178804b000e17940db80090ab20d64055814502920d0a011c041000a20a428a87fb0612206c1cf88211102048c175829707de08cc0118b850742127441a8015055a0adc034807b03e2012c2ac407b982e2aac40d898f07fa28bc13984d10a5625d4002851501b22ccc59e8523084e0c1c28883e7059a2e6c4108a691102207440f860f14fe013c62581230f7a2054413848910461be440b8059053212cc4768a1b0eca0f6c00c81bb171e04fc38586b5087a0f5c222892b0a860ed42a381ef035901ce40f87ed103a205424488230df200140d18499096603043b2802d02320a8a020c823000a2074413804f103e20a428a87fb10421db4555881b131e0ff4517827309a214ac4ba80d916662cf42918427060e14441f38a69035222043078a7f18961ef4615806f0b9601cc14c8a1b075e19fc47683db080e1c5c60b807b0032024c02085e480f714cc5c883c3087a1c8c20082fd0726170c621813308422e1438540738612206c1cf88210eda048c40b81f1012601cc178804b000e17940db8559001208a41ac8145029202ac1dc833c80df0c2440d839f0246056c175829707de08cc011807506aa0a4c42d83a1017220d413f83b503ce03f2004c81b073e048c40b800902ed013e40d83991042048c002806f035606a412a804f105101be3fd882c809f0dfc21840419036048c3b6804b03e2013c2ac8041071901ae4c78815075e156c0378a1a80c712d425d85e480b328bc40d8815102e211c02c405d8f7a14f2027c39f045e22b2018c81509620eec22c8030800b00143fd882c806702540614031902a0eec21788890852120c0c182b10949009640a8847103e183c53f8b331046263c413812f0532286c115400d801a2052002c8010009007e41383c1010500163fd8004802f08dc435400d89060032002c00510520c3c40a8823003e005c40c881d1042103c413875f048205040a18404803f001400b881f1052207440a88230dee206422e860100f60c3c207882709121d7c12686e30109005e2078821000a007c414801703da023c187819b0856206a00fc81b103a208c41080050262103c00b86df104e02d440a8489170a305c3fb87f50f261e3c555898f07fa29a4100819712ea207c3078a7f1052195418781e30dee1e6449b84b5011e2f14105875f047a12b450d826f14e6105400f88210a2e108a00fc82b185203b400f86930d0605943f681cd120e0bb448c86bd021d007e599851f167a286c3de83fd00660c1c288854b06fe2e6c16687b30d921d2439180d70306258402d88a50266310c0318c3f185e307444d8ba3171e0a7c476846f0cfd005e40d8823102a00144148655102e005c24880b71049005e4108829000a0c3c207801703360a6c14e8933104a047c12a81951035005e40d88151046103c4108817000a20a418780310262168c5c28aab1666263c1fe8a6900660c1c100805d089225d4288854b103a10541668b3d0a46207c30788270532286c4d2884714fe131c47683db03761ecc60b843d002e30a41ea801f178a22940998731178a183c41188170532286c4d28815108e263c599822b004900c60f984f1104900965cd86b5009d008e0f98416803f02dc4124017903e103c187865507ba007c40d4005903a001403f8826801707c440681c4800b206c0058005102a20744618829104e2f146258821081e208c3de8123032a154c120875f14d2286c00b8821024607ac4128309073e042c1f8801f00ae04540784017905630a400b88db102e23ac04783150809005e5c28aab1666263c1fe8033060e080413784af12ea14442a58a73081e205400b83f307da224421c829b11d5002e40d8aab166629fc4c783fd103a207c307800b060e001440a88270912230c4148b8510461bdc5e28c4b1042103c091801f105630a40118aab166629fc4c783fd103e183c0058307170a209c5e28c4b081e208c40a88db0532286c13784d1032e25d4288854b002e10545348a728047205c0f886df0736078c05a8a690ebe081c1008a1b032e09bc4ba8a730a2210542a580170d261a0c3f681cd12321bac361810e803f20941cf80ef061220840918815104e122437b8233004a0fbc3d9842308f215b404883370602) (q (ReplayFast.packedGroup 6 0x1e3fd882d1036208440c8123104e0014412824700a2006c37280068037205c0f88093009607b42b48437036e06a41c682a11052206440d8831024a085439b8042800f001440d88211032209402887fb105a001c03f8828800f206c40c87fb104a1fdc4108123104e168c41480070e921f6c3ec881509660014123882d052e09c41f087b307d60c5c18a860508ae0b3c256801b05a1001e40d87fb104a2064037881f10522aac517898f14360ebc03583fd09a21ef402089750c1e29fc4a7864b1042048c2b4800700ba269400282470c26205441386f3170a203c01e8a691696305c1fb898f14360ebc03583fd09a220643de8041084e25d419f881f0c1e29fc4a7864b09d22054423807b12b20134016870b0a3210f453f881f0c1e263c40c87bd14362054423807b12b22d2c016870b000a0e2400987f7096620b4379848904ee09c41f780551852108400e81330a9e1cc459a80570fea00c403e82fc809b0134466805280df2054259800510420144123882d0246209c3798489018e23641ef81d3012e0b2c16481d9098610bc414838901d21cec1f1826a803b0e04099801d0e6201bc222408790321ef450d8aab14d2021a038c81b058a0afc0c882bb072201c2043cb9b1136135c5d78bb1057e1ad436b85210059021600980bf102a1bcc1d9801910a5020e40b8821007e002a040c06512be118a03fc1a90356036a03cc9590d92016c5d18069914a01a203ac43311d501be5d78bb1058a015c36e82fd114201f2034c89b00cb20a460b801c80ab20544b0892b09fe03d40a84047902a1bcc25683bb03c6106201dc1a300f100762cf85a500ae0bf41c9806300d214cc61487ba802b205430082628027004c00a88011042019441240138ff6004a00dc3711021004e4138815003a205c414881d008e004c46d86e9003a205c413881d102a011c24488290026126446d801b1036005414b803a809323a41fb805b087a1c8c02b82fd0726018c0998421174620044ac8aab12cd00ee0028825048e209c040882b102a083c01d87490792026445186f3009100ee413801d102e20543008263091216cc29a85310de6006401d4049885e1d3201dc4750941006e00a882b10520c2440e881b0102209400e8817000a205440c85170246014402a82a1041e0df429d838d079209b422b85730e9219742d9803b047e08ec1d44013802a20ac184882510360e7c040801d102e001440a83ef0466004c25986f300fe06ac06d8049079601bc00d807505d901be40d80130356036c00884f910560e7c0ad8309103201bc01782ed0382125c19887e080eb0a5c03a407f902a007440b84b3002a004c4158233073e0014211807f02050206207801480ff01241e5407590560e7c175823307de0c2c03a839f048e20d424f80ea80fb018c1c9407b8102044459f817480e7067c0f0811880d70ff4139881a80d3311413040639886098202ecb3f0a45015e625840080a70bbc251404f8a96128a026c2ef0e2d011614284488083258c224402d8c8e2092015c4ff0059009e013881a8017002c410402582d62072011c10b073e015a00cc01910290076415800505ba206a00dc815103a180437984890d221a2c347856d09be068c2d9855f0a620eca00cc4510e9900563fd882c801b207c53f860f1245001600288248013206c517805c800f206440d87bd145e205440b8847134a286c555898f14d20442002c005104e01fc40e40059002001c410800503421452003c009178a2054002881d104e013c40f88210a2a208c4148015182e172c555881b131e0ff4517827309a214ac4ba80d916662cf42918427060e14441f3860f14d229fc3de80071056003450d83af0cfe23b420387170d920f6c61487fb0d26236c3fa88811896048c37c8019096a1fdc018872308020bf41c985c3188604cc45283c3170a2e3a00cc821102e07c427882f5103e20ac3f68c290096172c2f287a10176014c05a81d900d20734015810f0e462d2c2ed840106c60bf449d839317220ec2003c8151046001440e8827009e207c28a8009002a1fec40d88db182e269c2e58bc51556263c1fe8a2f04e61344295897501b22ccc59e8523084e0c1c28883e714d2183c53f8c4b0f7a001c0068a1b075e19fc47683db080e1c5c36481e9087600745a5893a800f206c0048815104e005446d8817009620840f881230ab206040c28515000a22040d3800710521fec0d481ab0612205c02581f105ea0fbc1a28053019e023c459847106390056410851500122f14555881b131e0ff4517827309a214ac4ba800501b22ccc59e8523084e0c1c28883e714d2220440e881f0c1e29fc0278c4b0f7a209c16680191556206c4c783fd145e09cc268852b12ea001428a80d916662cf42918427060e14441f382cd17362084411882900122f145348881103a207c3078a7f009e312c09187bd104e20541cf830907de08cc00a87fb170a147c60b86c9003607c402580070ab224ac02d88a507ae226c5d18b8f053e23b433f83af14361d7c0a580628037207440f860f14fe205c4d2805911da0f6c0dd80250089006641587fb182e1b240068a1b075e19fc47683db080e2e1400d400d903a208c40a845d0ebe1ebc05f804d0765002641080050a2a2aac40d898f07fa28bc13984d10a5625d406c8b33167a148c21383070a22) (ReplayFast.packedGroup 5 0x4040078c29089e0afc0134009902a001c3008817104e1bcc244850f104215f441487fb003620b440a88270de6001c3008489102e143c2be84b3112a00643a280150fea004c46187f70022200c5cd8b85131e0ff4517806b09a2109c5558007104e205c14c8b35060e008440d87bd008225d42888821102a1bcc25986010912143c00980150e8a20a45a588e9000a209430983f7009e1fec1c48123112a14142a8842f03d606840ca83f300ee00241ef81d303f2224461481d900e229a414e859d09f2085c19584cd0019004640f80bf044602c4042857f0c420044199401b902a122437984b3112a1fd400988db08c2207c3fb80730056004601c854707f5003660b804880130fcc40d81eb02461fcc18482330216008c078842b00da0aba003c8030ff6206c40a88270912001c4148009103e2094410881703e220644168437000a00a4418804b0712048c40a86f305ea13c403f80db0b460e6c36f87b301e604ac0ec84c30e920f4c0a8842f0506017c06b873702c6089c13a40099052206c4108007102e20643fd882d0246031c46c819504ce023c18a8404800f29a400288250c262e140038815104e236c5cd8a2f131e286c1d7806b07fa134440d88190f7a01042138aab12ea0cfc41087fb001a1a444148011103e183c53f894f0c9613a424486f3024612cc00d8481178a00244768b4b00ba0b1c4af8c1700f1006e40c800507122ec402a8697006a060c06b4011905a031c477400d800e205441388db173612cc4238bc50ff620b4517898f14360ebc03583fd09a2206c40c87bd0082109c5558975067e208409186f309122e1400282ed104a2d2c293861310520e2400d860f182e29a42ce801d0c9606840d481ab00fe10741638a7f002200a40278373005e2694364895f038200344ac81530e16015428c8068803b305c40c80050712184c5cd88150966211c3fd8aab145e263c50d83af00d60ff4268881b0f7a01044ba88210246209c3798489170a1674325841d058e013c364801d155628bc1d7806b07fa134440d87bd008225d420e82c71042048c2d18b9b105a07ac1ef81f9032a076403a8071134a016c08888a50101007653f800911da257c4ac8ba30a322294032889b010e01544d2818309c6011a00dc819000a20a440a84b3104e1bcc00388250c2628bc4c78a1b075e01ac1fe84d110361ef40208427155625d419f85271696236c5cd8847178a1fec4168821024612245c2881f15020a2406381eb11b20f7c0e9807703f2065420e82c703c607642618075009e29a442c820700c201c421789a50a0a163402d81e5037a22944af802d08ca2564385808700c9))) (q (ReplayFast.packedGroup 4 0xde2007c3f310420684448829d053602541e6400d800e206c41080091052205441386f30912004c25980150022006444a850509c61364270801b0ff6003c40f80bf044602c420780850afe196c1768621001a1dc429c854700761732007c1f108c2019c17680b10692209402582f5086600ca006c8150966110a004c007102e006c4108009002220a2004c827000e2054300881709661bcc3a28489112a14042818019002a1fd4009801d102e209c00388150c0212cc3798745001220a43fd8b9b131e0ff4517806b09a2109c5558299166a0c1c4d28847143201144ba85110912225428080150026154400c87f510362e14410800503d606841f98461178a200c46187f7112221fc14e829b101a20945a5861311d20fdc027800d0c1e088c042857f0c42305c23d83330072092c2a383fb030e162c0bc830d0216003a006c98f07fa28bc03584d1084e0c1c4d28815102e211c02289750a2223a4002861307ee013c40d8a81011a1f1c4ac8ba30a322294232800d0d6a24ec2ba8a6900b1007640f80bf04461fdc05880850afe196c3108333007214d42a383fb0b1624fc2d9401b8ff620b2008c815104e122437984b3112a140428187f500261fec34188db0036118440f87f70056162c00f400f98520122006c4d70a8a015c17e839300c6) (q (ReplayFast.packedGroup 3 0x206c4008821105200dc4124001903a200440d8821001207c440a80070c02209c379848900260014006800f103e1fec05f882d001612d425b84b9076615fc32d80b1000218844018825007e19c404181a30352009425f842f0992160c48b400b8026001c007881f017e209c3fd800d1036002441488150c021bcc24480050e9a006444a8207085e02c44018825105a208401f8015001606a404a84be80172084008800a802b0c5414d8244802320b4047808b10621ecc3a483010b66005c339400f80220024003881b1052205430088270912003a008c7fb1059003e1f9882103421fec401800f034a04d418b81070406) (ReplayFast.packedGroup 0 0x40e80010006206a000c0010ff620b2000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800081008004000000040000000000000000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800081008004000000040000000000000000000009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800081008004000000040000000000000000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 174, 206, 219, 228, 235, 251] 0x800081008004000000040000000000000000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

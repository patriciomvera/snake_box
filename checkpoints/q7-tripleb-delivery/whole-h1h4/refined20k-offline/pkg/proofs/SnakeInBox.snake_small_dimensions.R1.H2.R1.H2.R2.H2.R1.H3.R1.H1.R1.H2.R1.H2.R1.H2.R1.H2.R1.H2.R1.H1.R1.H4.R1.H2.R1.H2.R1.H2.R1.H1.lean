import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbd5732e4)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x125643484)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12c828)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x15eeb656a)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xdb5af24a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14167b284)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10c611266)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x18bf102ae)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x121812)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1346614c0)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xffdf83ee)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1508f0)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1288a0)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe615429813) (leaf 0x14685c)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1368bc)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c2782f) (leaf 0x1ee3cc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 12 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 41 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 37 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc4d82302)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xa611421803) (leaf 0x12d653278)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xfadee25c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14d8ea)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe05b924c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1448d8)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11161b268)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1da1b435865) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x123896)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a66d4d8)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x105e04262)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x17def42a6)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xeb5cf252)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1576a7290)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11de34270)) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc32835) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 5 7 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 13 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 24 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 16 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc157b2f4)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12964b276)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12d8aa)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14c868)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xdd5b3364)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1438d6)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10e615428)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x2bd)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x122894)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x107147) (leaf 0x1376674cc)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x102dfe3fa)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1776e72a2)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe7dc8250)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x152e9e28e)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1378be)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1ea3cc728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 4 7 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 26 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(start h 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 23 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 15 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xc8589310)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13165b27a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12f82e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x16c6d129c)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xe2dbe37a)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1458da)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x113e2043e)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee35c5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x124898)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1418d2)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10960b414)) (leaf 0x10e1b9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x184f022aa)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xeedd63aa)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14a864)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121e3c272)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 6 7 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 36 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 14 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 17 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 32 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xbf57723a)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13b846)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf4de2258)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x161ebc296)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xdc5b1360)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14267d4f8)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10d613424)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x2b5)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xce595242)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xce12423843) (leaf 0x13666527e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x101dfc260)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x151872)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe6dc6250)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15069928c)) (leaf 0x1f63cc718d3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x117e2826c)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1e61dc39833) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 26 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(start h 2 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 8 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 38 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 23 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 29 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xc6d8623e)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12f65727a)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xfbdf03de)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1696cb594)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12781e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14968b288)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13583a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xd5da4246)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13b66f4dc)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x107607262)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1816fb2a8)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xed5d3254)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x159eac292)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11fe38270)) (leaf 0x1a233c658c7)) (.fork (leaf 0xf21d42a835) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 6 4 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 36 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 10 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 39 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 17 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 31 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xc357f23c)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13c8c8)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf8dea25a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1656c3298)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xdf5b724c)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x145e84506)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x110619268)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21b43584d) (leaf 0xba16c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd1d9c336)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xa212422809) (leaf 0x1386694d0)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x103e003fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a6ed2a4)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xe95cb252)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x148860)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11be3026e)) (leaf 0x1d232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 5 4 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 20 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 13 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 27 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 23 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 16 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 30 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xca58d240)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xca13424845) (leaf 0x13365f4bc)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xfedf63ea)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x16f6d729e)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe3dc037e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14ce9228a)) (leaf 0x1101ef))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x114e22442)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd95ab248)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13f677282)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10a60d418)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1887092ac)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf0dda256)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15deb4566)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a844)) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39867) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 37 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 54 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 14 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 28 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 18 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x11d80a)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x126645274)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf3de0258)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x160eba296)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xdbdb035e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xba14426845) (leaf 0x141e7c4f6)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10ce12422)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x18ff1862e)) (leaf 0x7a0ec1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xcd593242)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x134e624c2)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x130830)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1736df2a0)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe65c5250)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14f69728c)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11762726c)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 50 4 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 12 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 8 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 37 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 29 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11f88e)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13d84a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xfb5ef3dc)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x168eca29a)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe0dba24c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x148e8a288)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x111e1c268)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd4da2246)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13ae6e4da)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x106605262)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x154878)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12a8a4)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x149862)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11ee36270)) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea1cc2a835) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 13 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 10 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 31 5 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x11e88c)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12a64d276)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf7de825a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x164ec2298)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12689c)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x145683286)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1348b8)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x63e)) (leaf 0xbe16c2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xd159b244)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xa212423809) (leaf 0x137e684ce)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1035ff3fc)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x152874)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x129822)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x153ea028e)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11ae2e26e)) (leaf 0x19231c62889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 20 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 51 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(finish h)⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 23 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 30 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x120890)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xca13422843) (leaf 0x132e5e27c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xfe5f525e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14f86e)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe35bf37c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14c69128a)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x114621440)) (leaf 0x2023045e8a1)) (.fork (leaf 0xde1ac3382f) (leaf 0x17a2ec4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd85a9248)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13e675282)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x109e0c416)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x15687c)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x12b8a6)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x15d6b3294)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122e3e272)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 14 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 28 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 11 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 40 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 25 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xc05792f0)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x128649276)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf5de4258)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1626bd296)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xdcdb2362)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x142e7e4fa)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10de14426)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x2b9)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xcf597242)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x136e664ca)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1025fd3f8)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x176ee62a2)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe75c7250)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14785e)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x118e2a26c)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1ee3cc6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 4 5 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 50 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 12 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 41 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(start h 4 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 8 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 23 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 15 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 29 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xc758730c)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13065927a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xfcdf225c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x10815f) (leaf 0x14e8ec)) (leaf 0x6b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe25bd24e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x149e8c288)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11361f26a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd65a5348)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xd613425843) (leaf 0x13be704de)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x108e0a264)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15587a)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee5d5254)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x15aeae292)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1398c2)) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 36 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 42 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 14 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 28 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc3d802fe)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12c651278)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12e82c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x165ec4298)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xdfdb824c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x146685508)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x110e1a268)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda1ac3284d) (leaf 0xda1ac32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xd2d9e33a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xd212422809) (leaf 0x1408d0)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1318b2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x153876)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xea5cd252)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1566a5290)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x138840)) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439835) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 5 5 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 13 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 9 7 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 16 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xcb58f240)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xca15426845) (leaf 0x133e604be)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xff5f73ec)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1706d929e)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe45c1380)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x14d69328a)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x115623444)) (leaf 0x19631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0x17a2ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12581a)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x142854)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10ae0e41a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x15787e)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf1ddc256)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x15e6b5568)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x124e42274)) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39867) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 7 6 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 37 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 54 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 28 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 25 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 18 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 49 6 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbdd742e6)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x125e44274)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12c8a8)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14b8e6)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xdbdb024a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x141e7c284)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10ce12266)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x18c7112ae)) (leaf 0x720dc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x121892)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x134e6227c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1005f93f0)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x172ede2a0)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe5dc4250)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1468dc)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x116e2626c)) (leaf 0x1ca354628c3)) (.fork (leaf 0x108a0f) (leaf 0x1f63cc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 3 7 (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 41 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 26 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 37 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 29 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x11f80e)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xc611421803) (leaf 0x12de54278)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xfb5ef25c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1686c929a)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe05b9370)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x148689288)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11161b434)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd45a1246)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13ae6e280)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x105e04406)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x17e6f52a6)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12a824)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x157ea8290)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11e635270)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 35 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 13 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 43 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 10 3 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x11e80c)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x129e4c276)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf75e725a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14c8e8)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12681c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xda1742680d) (leaf 0x144e82286)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x134838)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x2bf)) (leaf 0xda1ac2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xd0d9a244)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x137e6827e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1035ff260)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1776e75cc)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe7dc838e)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15369f28e)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x11a62d26e)) (leaf 0x1ae33c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 20 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(start h 7 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 23 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 15 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 30 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x120810)) (leaf 0x11018f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e8cc)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12f8ae)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x16ced229c)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xe35bf24e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14be9028a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x11462126a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1ac3384f) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd7da8248)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13de74282)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x109e0c264)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1857032aa)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x12b826)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x14a8e4)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12263d272)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 14 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 40 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 25 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xbfd782ee)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13b8c6)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf55e3258)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x161ebc576)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xdcdb224a)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x142e7e284)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10de14266)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x2b7)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xced96242)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x136e6627e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1025fd260)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1518f2)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe6dc638a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x150e9a28c)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11862926c)) (leaf 0x1111c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ea3cc6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 4 4 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 50 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 41 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 26 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(start h 3 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 8 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 15 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 29 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc758723e)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12fe5827a)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xfc5f13e0)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14e86c)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12789e)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x14968b514)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1358ba)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1da1b42682d) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd5da4346)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb613425843) (leaf 0x13be70280)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1328b4)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x181efc2a8)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xeddd4254)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x15a6ad292)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x139842)) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 36 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 10 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 39 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xc357f2fc)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12be50278)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf95eb25a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1656c3584)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xdf5b736c)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x146685286)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x110619430)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1b435865) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd259d338)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb212422809) (leaf 0x140850)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x131832)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17aeee2a4)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe9dcc252)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1488e0)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11c63126e)) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439835) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 5 4 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 20 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(prev h 13 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 16 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 30 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xcad8e240)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xca15424845) (leaf 0x133e6027c)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xff5f725e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xd619431843) (leaf 0x16fed829e)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe45c124e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x14ce92522)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11562326a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac2782f) (leaf 0x1da394568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd9dac248)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13f6774ec)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10ae0e264)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x188f0a2ac)) (leaf 0xda1ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf15db256)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15e6b5294)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a8c4)) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc33837) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 7 5 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 54 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 28 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 11 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 40 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 49 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11d88a)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x126e46274)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xf45e1258)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1616bb296)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xdc5b124a)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xda14426845) (leaf 0x14267d284)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10d613266)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x2b3)) (leaf 0xea1cc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xcdd94242)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x107145) (leaf 0x13f84e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1308b0)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x173ee02a0)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe65c5388)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14fe9828c)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11762744c)) (leaf 0x1ca35462845)) (.fork (leaf 0x1e61dc39853) (leaf 0x1be35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 19 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 12 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 26 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 38 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 29 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xc658523e)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13d8ca)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xfbdf025c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1696cb29a)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe0dba372)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x148e8a512)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x111e1c436)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd55a3246)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13b66f280)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x106e06262)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1548f8)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xecdd2254)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1498e2)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f637270)) (leaf 0x1121cb)) (.fork (leaf 0x1ea1d439835) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 13 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 27 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 10 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 39 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xc2d7e23c)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x13c848)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf85e925a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x164ec2582)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xdedb624c)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x145e84286)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x10fe18268)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd1d9c244)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13866927e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x103e00260)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1528f4)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1298a2)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11b62f26e)) (leaf 0x1b232463889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 5 3 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 51 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 13 3 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 42 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 9 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 23 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 30 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xc9d8c240)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xca15422843) (leaf 0x13365f27c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xfedf625e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14f8ee)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xe3dc024e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xb615429843) (leaf 0x14c691520)) (leaf 0x3dc3f8780ef1d43985706e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x114e2226a)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1de1bc35867) (leaf 0x17e2ec4f89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd8daa248)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13ee76282)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10a60d264)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1568fc)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xf05d9256)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x15deb4294)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12363f272)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108175) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 7 3 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(inc h 14 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 44 5 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 28 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 11 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 40 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 25 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 18 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xc0d7a2f2)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x128e4a276)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12d82a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1626bd578)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xdd5b324a)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xda17426845) (leaf 0x143856)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e615266)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x2bb)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x122814)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13766727e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x102dfe260)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x176ee65ca)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe75c738c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1478de)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13783e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1f63cc6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 4 6 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 50 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 12 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 26 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(start h 5 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 23 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 15 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc7d8830e)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x130e5a27a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xfcdf23e2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x16bed029c)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xe2dbe24e)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc214426811) (leaf 0x149e8c516)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x113e2026a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x124818)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x141852)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x10960b264)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1558fa)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xee5d53a8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x15b6af292)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12163b272)) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1942a835) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 28 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 25 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 17 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc4581300)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12ce52278)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12e8ac)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x165ec4586)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdfdb836e)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x144858)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x110e1a432)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xda1ac3282d) (leaf 0xde1ac33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x123816)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a66d280)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x105603262)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1538f6)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xeadce252)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x156ea6290)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1388c0)) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc32855) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 5 6 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 13 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 24 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 16 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xcbd9031e)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13466127c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xffdf825e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x150870)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x128820)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14d693524)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x13683c)) (leaf 0x1c634c61883)) (.fork (leaf 0xfe1bc3382f) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12589a)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1428d4)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x133836)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1578fe)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf25dd256)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15eeb6294)) (leaf 0x2023e46c8b9))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x125643274)) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 7 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 18 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cc27a872e9a7b11943964d3b84d2098c6324d398e5e0d541ae8bcf06ea31a269bc725020a0ed465a4d1b84ea346a624c63d1892190a69ac6f70aad34ce08283649a6314742918d1e9a5f15b429285ba9a5b1ccc36c87cf0da934ae38f805b03e2028a694c4a30e3d349e1a08d2587fe0f3a68fc64d1a3d348e18582f31a430b0c1628c649a2334443198d1f8ca231aa68ec4a50e3d346e1368c649a3303040618c689a2f180c3038c669a2b0cfc349872e997b113c65e8d1386161c7a688c72b0c5e31343194d0f9a16343615d82b718c9342e1378cbe9a130b0415f8c649a0f0a8c1548c689a0b2e145ca4cb7996e27da681ccb713e9340665b89f299ff32dc4f84cfd996e27ba646cc8d121933ee646890a99f332344844cf7991a241a67acc8d1209322664488fe99e7322447e4cf1991223ea677cc8911f133b664488f6991f323c4704ceb991e237a674cc8f11b9339e64788da99cb323c46c4ce3995e2342670cc9710f1337e64b887699bb325c43a4cdb992e21ca66ccca310ad327664e884699af32744224c9f993e20e2649cc9f106d32a64148ca91926206a66acca9102d334e38e84f899a31c742184ccf8e321092666c71b049d332e38b824499931c5c1214cc78e2e03d265ec453089e32f2662c2410b8e1cba661c26707293306302872c997f0c141794cbd8e3e00d404f4cbb89a2134c39f4cb9817a1c8265bc9eb18e627b265ac14f0e4932ce39185190f56145a658c84f10a2302e228805f0e55323e46a8c7111ad322647988f51917041c3924c9991c61dcc4724c95921e2444648c1350e4932364808c791205326e241808d0e4d32b646088bf11261db444a4ca7915202b44554caf995e22ec45488ab194232bc6528c971176329c4348879111632bc64b8ca31176329c45e88a11146224c44a888710ee32b44334ca190fa1dac43f4ca7915622a442f875f10c132be6578ca7192e21ec652886d1942217464e884d193632346488c951932322c6448b9317221f72644cc890fd5322e64587f8993332644014c95992a2042648cc911041323664688309937326c41f4ca7992e32946518c9d193e223c448887d10fe21e4434886b10be218442c88471072329c6498c8f1032206c40a88091816201a653c8291046209405a8ca6995f325c6528ca3114a229c44988951956222c43c886b195b215c427875b10a132ae44a889310fa1d9c43f4ca99952201463688069953323c4044ca7895a1c8264bc86f18ee21c2652cca31942216a651cca3194a325c6498c8f105620b44128819103620544048c09100d329664f883a994732744244ca19942327c64d883c994332744254c9f906631d441a4c9d908231bc4214c9b991a325c4174c8d9922323440f4c91992a32444074c95993232544004c999932326c5c88b8f0fb5326e64487e89933322c3fb4c97991a324c40e4c8d992232344064c91992a32443ff4c95992a325c5c78b8d0fb1325e64487e6992b322c3fa4c93991a323c4054c8d992232343fe4c919922324c5c68b8b0fad324e64487e49923322c3f94c8f991a1fec6478c9117122e1c3e94c9199121f82647cc8b0fdd32366468c8f17162e243ea4c8f99121f8a646c7f119171c6c3f64c898e2e1f7a643c0090f52002a642c0090f4e002a641c0090f4a002a640c0090f46002a63fc0090f36002a63ec0090f16002a63dc0050e9e001a63cc0050e9a001a63bc0050e96001a63ac0050e92001a639c0010e8e000a638c0010e8a000a637c0010e86000a636c0010e82000a635c71d0e321cea634c71b0e2e1ce2633c7190e3a1cda632c7170e361cd2631c71100153186387800a98bf1bfc0054c5d8dfa002a62dc6bf0015316635e800a98af1aec0054c558d1a002a629c68b001531462ef8006989f17740034c4d8bb6001a625c5d9000d31262eb8006988f17540034c458b7e000a621c5bd000531062dc800a987f16dc0054c3d8b6a002a61dc50b000d30e62848006986f141c0034c358a0a001a619c503000d30c62808006985f13fc0034c2d89fa001a615c4e3000530a62708002984f137c0014c2589ba000a611c46f000d30862368006983f11ac0034c1d88d2001a60dc467000d306621f8002982f10f40034c158876001a609c439000d304621b8006981f10d40034c0d8832000a605c4170005302620a8002980f001c2098004980b001c20880049807001c20780049803001c206800497ff001c205800497fb001c204800497f7100c0044bf9865e00225fbc26100092fd612f800497e709740024bf184b600125f7c25900092fb612b800497d709540024be984a600125f3c22b00012f96114800097c7089c0004be1844a00025efc22300012f76110800097b7087c0004bd9843600225ebc21900112f5608d800497a704640024bd1822e00125e7c11500092f360898004979704440024bc9821e00125e3c10d00092f160858004978704240024bc181be00025dfc0dd00012ef603480049777019c0024bb980ca00125dbc04d00012ed60258000976701240004bb1808e00125d7c02500012eb60028023000d2eae0028021000d2ea6002801f000d2e9e002801d000d2e96002801b000d2e8e0028019000d2e86000801700052e7e000801500052e76000801300052e6e000801100052e66000800f00052e5e000800d0005) (ReplayFast.packedGroup 6 0x1cba73ac35b0e5d39ce63c811c9ce305443924e6f828e1c8a736c1490e4539ae1c987309cd30e343984e6787221cc2732c38f0e61398e63884e49cc331f410e4e5f853a1ca272ec29b0e51396e1ca87309cb31a8c3974e578a2e1c8a72ac5190e45394e28987229ca31a943974e4f990a1c4a726c6430e59392e31e872c9c931b543994e478db21cca722c6d10e65390e2c787269c831a6c3974e3f8db61cca71ec6d70e6538ee36987329c7302ec3904e3781721c8271ac3d10e6538ce0f487269c6307ac3934e2f89721c82716cc6f088138ae25987209c5312ec3904e27896a1c82712c5910e4d388e25b87209c3f162c3934e218b0e1c9a6facc87080d32861bd83810e79382e01a872899d333a470588c91196230445f8cad1942382c4648cad117e230446584c90e4222ac45788991bea21f464d887e99431c7c06488a9115e22646fa8c9d90fa020443f4e0b9c16327445588a9194232744548e211c16387c6fa889b1102336c6f38cb119ae324c6f88cd510261d5440a4e21993a22a4705871f112a226470f8df49943224c44c8ca11be9387e43e807510fd387610381ec9c372a7c6cd8aa09c33050c3914e1784f209fc6324e15811202146324e138a52347a708c33d18c9383e1c987309be337c44134c9d993a22ca6accd5916b538366ac8b589c17327445a4cb19962214a6f3cde710c5382618587289c0f264c2b389949c0b2a7c3298aa097df1ca414b8bef0531380e4e88cdf139d38064d089930f1226526ffc2f10eca0bea6fec5970b1137ee082836c9b7736ec21787209bf31cc41a28df7876a329a654c1570e49338e0808724994f0e4c3c9838a99571cbc11e83ef06a9325e327864b0e7d329630286091a4b34943994ca38e3e029c3a980a29a6b118c69a4caf8776048c1cb4cdf99be32bc10b8724995f16c43904cdf8e4e08342d9872099c30c841918721191f118c2594d679ace1cca644c2e10ca61caa646c72f06720e741aa4c9998da106a69fc0f11a7e1c8a6f9cdf3193232346448ceb11e2323c6708cdf195e328c6528c9711a222fc469887d1956329c43f887d118222fc4278851012a124c38f4ca790ae21ac653887f10fa230445f885f10c202ac2548720994f21e44338877111a228465388b699bf337c4438ce3195a2272670cce3195a338445088b9195e234a64ccded123537ce497892d1be6247464c891e9be733ac4768cf319f6327e6f6891899d733ac64f8c9d117237cc67088a2993f233c64e88b3115222ac46688c10ede22fa64ecdf3113e22746558df599ba220a6f9ccdd19be222266eccdd1be637d464e8c9f1be232a26faccb110a937ce6f388649be337c43908823085e20926f8c8231b7620926f7c9dd18fa277a6ebca1718f628626d2c729144a09cc5134d699ad21c845668327159d35a65668d69159d373e3948dcf1b4a1cbc59586b51659373e3918b2b07562cb26d2cb2b1b4a2cb26accd5916ae373c5aa4d598e5e35645ab8dd716a935666ac873299b32dd46428b76992b2df46438b7e99c3337c4468ce11bce32944344cdf99be32546588cd8992b379c4334cb1909e32c438f805d10a137b64878ded121e32543938511122137b6391891102561cc26f5c72d1412174c5054de9932607744ca4de790be34f44304de5917e230426d84d918d534a652a8a6714d2296c52e8a4f0f2e291a5e2c725029e2f140a94c4798d631dc6344c4b8e5e312c623869a9b2b1c7c18683051b2a34a26f1c2b30e513786588837f1625377e39786a10f8a1a8a6eec62d0e55376e15a82ad18d1376639986d10f961b62661c7310766330a6ebc3e31bab373c3974dd387a61cca6e8c5150e45324664885110e4d373e37283e70e6537362618c6a9b9705e40bd8c649b93346401780a09b8f167c0fd87229b8b1b843974dc387320e8c39e4dc1814602a42cd80330e4536fe0bd804e9b7b01cc3904dbb808a1c926dcc37506ee31a26dbc07700f631926dac34f069a31926d9c72b0c661f1431a4db18c5e1caa6d7c69d0e5d351639686471a8a18f26d6c1c918d136ae2cd859f0e3e0c4c6d4c05b013d31066208c550e7d369e0d38759035536961d087309a2b34541c64da394fa188453f4da18a4a14ac39f4d5996aa2d5c6ac86e90e55367e39385ad0a7a16326cec59b0b11366e331865d18d536661f782d29b2f19043964d9588961caa6c9c94b12c136464c981cd1329363e01487289b1b1eb425e4d8b8e620d041d98d7a9b1318dc3954d878e620d046c2c3b51af5360e32387b10c8936060f287269aff143427484e49afb1cc41c5879d071d35ee1c587309af32cfc6408b409aef1c1438a4d45983a35126bac0bf0e4135ce36a87c30db535c617a879905e135be53c8a8a98ff2b6463f8ada9ad72d846b54d6d87860942641cc8316d535ae6418b689abb35743954d698d121cb26b3c3d70f0e0f3a6b2c72703ce1e146a14d638e46145461985129ac311cc2204d5f87ca0f4a6aec2d50f1e0b5a6adcb1106f22c4a6accb5507e22d5a6abc65f0e7d320e5b28c8316cd35466a887209aab151c2a28c669a97185c6a54d538b161f0c2c84d5189661ecc25a4d4f984631aa6a6c5430a82319a6a5c61518cd35260ac8724984330846354d478e5a19143e6863e9a8b31446354d119a221caa6a1c1e30e4d350629e87329a7f)) (q (ReplayFast.packedGroup 6 0x3dc609983bb1af537561f98dd49edf17f42fd873e9b2b06d40db8cb49a27344c18584c11b293db603c807d18c93dae2cb8f5d0b253da6662823f0e553d9e0918d849ecb38843de8ea69ec7062c0c48f369ec308140f64f5f9b0e1c927aec50f0a1a319a6d4c02b1b51306e60d8c1f1c5d313e72c8c4f1b5d3d6e09981230e46165c6488e249eb30e747a64f5783fa1cf27aac13302461c8c6488d9c9ea70d1c19883410e5e1b8c71d4f5198161c7a75dc72302c200c475d4f4f84de01f479d4f4d9cd21dfc72d4e11867638426d4c71f03ee36a27a5c5a90b2a354a7a4c2331d353d1e015807d02423a027a2c73307ca062c6e94f4386960d246324f4182ba05846344f3f80b63aba765c0511d953cf60fd81ef1b3d3cee01681371d013ce62428e2c9e6f0a041418c649e6b1a3c3488c669d5b17447564f338e5219f418a872a998b33143944f31873a1cc41988cc29e5f0e741338e669e5b2bd45824cb195d22b146584f2b95462aca794ca8115253c9e52f8a729e4b28dc5254dd7946e29426f7cdef1bad3c8e4cc89ae9e4326644da4edf9dba260a773c96f130533f64b7898899cb33944b04ded9bda24f267cc923127933fe6f689369bd7248c49b4e039b4a380c5304da59b4a37ac5264da59b4a33fc67c8cfd140136966d28a3899ff3b9467f8ee7138d3b967718ee513613b8e7708ee313353b8676e8ee113093b7676e8edf12e13b766728edd12c533966768ce5129933b66f68ced127137b667a8ded124937f60998727024604e46fe87229b932e9c5d2871f00e6372269dcb99172e31b401f8d3b004d35fe76a832a9a5f31bc03b8053031e013a63ec5a118fa34ba623c2b50bf217fc1568c469ac3185c2228c6f0a6e117c6b04c7198e21a442a28d7e9e3f1bec2e54f1d8e1a1ae26acc70d0865336638585709b9f0f0c1234cdd878603da675cceb19b9379e67588af1bce373c4634cf599d633d466c88b09af335e46ac4d699ad23562775cd791dd53c6e6b48eea9e332c3458f4f17961e2c7278acb0d16393c4e5778b009e232bbc57f4f0f957a324a786ca9b155d3c2e54e8aac9e132a6c5564f0794f22a32782ca7b15153c0e52b8a6a9e0329645354eff94b229b277ecce7148532de4dd8cb69df726f465b4ef99322269277bc98f13493bd64c889a69de725a44bd4df39be62562778cdf312ad33764578cf499d733ac66e888499d7220444d4d0596de3412674cb6d1a0933ce5b78b7299f72db45b94eef9dde250264fceef127d37ce7778df3128533de67b89269ddf3bbc64f8cfb19e633a467588ee9ddf33dc4954eed99ee24a2682cb711a09320e5b18c829ab32d4c6ac4eeb96a23562706cb4f1c193ba65a68e0c9af32ca46bc4d69964e35e26f8cb251be133565918cd499272b2c6494cd79592335a63fcac718fe35a45694c7f98fe2b7a701ca491bd7369451a4ce7940e339a677ca0519dd33c65018cf09baf27fc67c4da599fa36946eb89fd1bd628326ebcdd7143536966d28a28996f273465b4d039396340a680c9c91a0137be4e28cfe99fb3b9c67e8def1386380c4e94def9bde2782773c9ad1dcb265c771c9811dc325b476fc95f1dbb2524672c93519db37b44904cf5918a379a6f6cdcf1bda33d467688e7118633926f6cded1225373e4568cd99102225a66dc81519b532564098cda9a0b341464a8cd916f5325664a8b829a0b34146e78cd916f1373e64a8b809af335e459e8dcf166535e66bc8b469be337c459d8dcf166137c66bc8b4499ab335459c8dcf165d33566bc8b429927324c6b48ad6992731fc5714cd799ae35a456a4cd798fe2b82658ccb11ad22b42658cc7f15b9339e6738cb11bd62852658cdd71445339e6d28a3099df33bc6738deb1425339e6eb8a2099df36945174cf199e233bc6f58a1099df375c50f4cf19b4a28b267cccf919e237ac5074cf19bae287267ccda5145532de65b8cf91c06276a67ccdef13d1340e6818cf91c06276267ccdef13cd34066808cf91c06275a67ccdef13c933fe67f8cf91c06275267ccdef13c533de67b8cf919d223ac6784cf79bda245a6f3cde719ee33bc67388e89bcf37b448a4cdb99b6379c6588cd7192633546f84edb8846382c38f4ed9966a0edc59b4ed795860c345604ed58d0e1cb26dfcc6f00c636fa769cc71025e03fc0704ed198de01440274ecf98de01b4031804e9d9b022c0c68207027607b2765cc6f1b7d3b266398235066a08b2763c6810d0e1a146de82f89aef31c4096810101c1321e6438d769d8b31bc6b04ec38e661b8c34786d29a4f349c3994ca7994e1cc2760c3b9190e0c7c2034d1d8e3e12843d78d1c9d7f1c9c6c0877d03d13af663c837701f60574075811c9d771c8c0a28771028d3126624872c9aa7354c3934eb998ee01aa75bc3d50e653ad61e787329d670f5c3994eb18a361c8a757c2d30e553ab663985c0990332043604eab8d3e1cba642cc8508093aa6051871e9d4f16343934ea58b121c9a751cc7708e13a8631f872c9d3f191c3964e9d8c621caa669cc8b19a53a6e639822c9d330d543974e9798e2038274ac2d10e553a4e16a872a9d230b643954e8f85ae1caa746cc6f009d3a2e04e871e9d13027c38f4e8781421c7a742c0a50e3d3a0e14b87289d0331b40134e7f82aa1c9273ec2950e5139ee1ae872e9cf30d643974e7786ae) (q (ReplayFast.packedGroup 6 0x2ee45de81a89c2725144a38fc11c2541e629d853918cd41de61c8c6a9d732eac5d48ba31b5a3ae283aca9f05ce2a82839cbab1752230445f8fa501961c7c8028720a0e33f9c6ef4e4f8dda393a6e3c7271b8e41be70f87bf1d49378e52d8de314b941b652e8a5b05621ca2835ca5b05121ca264aca5b0f2e2972795cf2b192941a6182872aa0cf1c9c71087b51c85419606484d90e3d418e23e84450a5e4162830c2730e51417e4bf8e07130e2672787c71f112a3c3a7c8d0231f213ae668c8eb89b5b071c6d6505d85720f941ec4da98e3e0c2438f807d1b51416e6088c2f1841416630984611c59415e15f823304c63f3a828c13d172e09d40169050a0ab00b47414ca1818a031c6508d1897df025c04c8bef1a3138064d18e0112fe261a829ce310ec6350a828cc651b6e3a02827cde71f5e31aa826c3850e79412e617855d1a9e365a824c39d0e51411e8118afaa08b112c6354f2f87763cba821c3b506c941061da836ca07f12442478c66a07b38dc3b08e38a07734f472550398dee1b727b4cf690e5136763938f5d1b3940de2d685569ca339443974f5180ba3d4281acfe718ea31a2728ceab0f763942819c10106c932a63928e7f0eae32a2818c72719be14f47b2502f805e31a2816ca4714ca28cc792502b86120af47c04dcd89823732771c729047a0e747414bcd834a2f340d44cb1818a031c39e4f458e460e7439784f30d6a394a655c72f073a32aa759c7331d660d3c7a28db49d671ccc1f28eb71d6606246844f459a123d12787cceb19ea3f8c4544e5d9a1a3e4a73ec7291cfa1e4c72e4f8787ca3aba67bcc7918d536263958d891d39336e66d89330e4a1c8c48f8fbd19ee24ec4a74ed99db23e1a6b4ced91ad13b5e76b8f0e992b325476b8cb099ab3b6466a4c7f9dae31fa776ccdb1dd937be7cd8dee99e33e6c6784fed99b63fb477189b499df3e6c6774efd9f363bf264fccdb193d40a666d8cf69bdb3fb466d8dec9ddf336c7774da599b63e6c7f68da49dbf336c7f68ede9dc3336c7f68ee09c073fb466d8f9b1c0629ca67fcfed19b633fa772ccdb1fda3b92813cfed19b63b8c4d74ce599b63fb46724ced99b63fb46764cf599b63fb467a4ceb99b63fb46754edd99b63fb476e89889de73bc47794f1b9db23c6a6bcced91af13bae76c8eea9be33b646f84f13992a3c4a788cc951e21335e76b8cd699273b5c55f8c92a04b32545755023992a2bb2810c47b08fe319a80fc40107620c941098df4a03b040c74b501b825a04c46325019827604f463250178c1618346335015876a040465a4dd197e231a2758c7231d621eec6e84d499ce21dfc6a44c4794b6311c52e50138e620eec09b8d7aa0231c7c185802d1d11403e4c981db13294036135827118c9402e395805b07de3a52804c7330a7a1bdc722500788b6365a75fc72703e23afa6aec72b06123572802c8c1099222fa64ec87d10fe327423c871ea00703540698dc29b3f1c9c29e87271b3e16b43de85869fe33cd47f88c66a0031c9c09982051c613ffe391841f0b46394a7fecb111fce2c4a719c727040e01c47194ffb9fda336c4998ce49ff30e9c0938db19cd21e7c7324c0b854a0a9c39e4cc5998a0b3c6058db09fef1c7c74387591d093ede7db872c9ccf1cc41d381231ccd3fd60828ca89fe701fc0f88ebe9be70bec7c082771ed93fae2cd805b0e3d3fc639786e10b8636ba778ccdb1de23fc44988fef1fd637ca7f8cc9f1be53fbe7de891c992b1cc4572834715cd336e4718d3f11c93b6676c87309fdb3fb466d8edb19293fb63918729192a00dc66d4f9b9f361ca276bced70e513fae67b8eee9fd30ecc1b24fe78d621abc6354fe586220c5c39e4fe39182032445f4fe186120bf27efc6f70df23aca7eec02b1d013f6e6098c171c4d30467178c111c553f66605844f1d1d36263d78d889b1f363c01c8e809faf0ed41cb4ec588ba3b127eac72702663f4e1048d649fa308dc7e7c24b1d353f36390842b1aa31c842318d509f971334265873e9a5f018c6974f998e4e08147cc4fc98e5a1bdc2318e4a9f8f356c58c4fc5928a05cc4a34de7932615a44ca4cad926637aa675cceb195a379a7e1ca3b149d3f064a28521128d3efe58886b116252ec67548bb11d113ef64a28165128d307660e872c9f770da43c8836c9f731c8c27685211ca93ede32884591c993ed657b8b069f6733ec6744fb192d625ca7d7c9930ad62652617c55d185e155a7d6c18d031e31927d5c1810306319275cc0611d713ea62f987c70be93e9e53f8a829f2b3e543964c1d88b63934611855c9f0b0dcc7c24e9f9d3e30747254c618dee118c69a8c2f0ab930f661e8c610e7d3e9646088bf01ae036c6344e639cc6319a7d1cc6b1a3e173c3244fa199221c8a7cfca9715513e76398827b1ee13e6e4fc8f6913f53e660998d429e8f01047a34f97849a3a6a7cacf951a3e39327cac72d0f62116c7bc4f9386120bca60ace53182a39527c8cafb1f1f2c2458c4f8d82661c927c5c3211bfd3e266448c689f0f3c6c6f88c831dd233ec6b58ce89f0b0dc439e4f838aca31aa7c0c2f70f2a0bca7bfc973130d3d367a687309efb1cc41da8f7298431cb439084631c9a31246108e2e9ef7159422d855c9ef31cb468f8c6b0b9e3a7a7bbc721098211647174f7587ca38d27b8cf710e613dce39881331af5) (ReplayFast.packedGroup 6 0x45862fc8c6a9f67320c6b58fb29dd33ba46b5515fa2be45846945159a2b232747fd4ed9a2c23b62793d15f1e4d3fb664e91591fd93c1e8af8f069adf457c6b74ded993a37b276fcc9d22b23b7a770cc9d22b23b8267fcc9d19fd3b9664e91591dc9409e64e9159204d339664e915919c933b664e8cec99d732746754d93a2b2364a76ed159193a3b72779d1591de53bc68ac8ef112d225f2641d161190535ae8b08d6aa2fb457c53a517ba2b2259a8bcd15912c945de8af8a76a2eb1c842d68dcd1b1b3634717517388ea373425351718e420c84178516f85e61da417d4f838ac63e0a71cc0611c71380e70a82f09b4b45648af8c9d1b4a3c9c8b18e02a2db36444bf516ba24631dc7f35169933e25ac77351678dc2016c395516583a61cf2790cf2121f9428e39986e3214544960739124a2c73254523516196ba42cc5af515f94de457c537872d0c1229c28afc72b057a29c28aec98d1c01456e0ed81d718d145664ad915512b9455e39883a71e9945560c3853f0e4d454e03f830b05e5450e394872b1bfe0bec38f830d228539e673d87751cf145468238b08a29f17842f18c66a0ab0c4c82a4c8d8e5e08f46464f239e4637ba76dcedb006e1c8a8a6c17f0f8640028a5c32100e60bd28a4c32100e60be28a3cc9d0e4222ac7f18cec993744547324f0f8e620ce47ac5069a1961844302906905f13b4e0738ed299eb327467a8f0e993b21f443f8c9d19361c828a2d02514a5450e2278ddca283341c0e88c0a99eb33d46759005115544fe1d38e64a27b337c2bd8d64a27704bc09b8d20a2730c6c18182f4a26f1cbc634823b1a71376e52d8ddb14b944d687e899d136544ce52d8cf714b934060bb8e30a1fb43f46804defa1fa37ba681d0fd1a053bee87e8efa996f43f465b4da5a1fa3692701d0fd1c0541268248730a2630c4c395512f9c220e741cb512d811200f474050398c2240e27c8c1bf037632d2782c7330dce18147244d29947629546948eff14ee3c145438f09152e421c5548f15212a3e4476c512b8e661c243088e449ceb1cbc07683771ce944a67028a909f6326847008e071f61449e399853d0e0a1bd471e512587de0692891c387071231a2890c3470e61400639390010ec63e6288fc9450a52251a88ec72d0b9e19346c1511b94b617fc52e5035871240d283bcc1520ee395288cc3dd1909445e31286231c8144561d48728a2272e845cd8d20a2233edc7bc510f8b2a167439f5045a08a1caa886cc7b18d540d61c39034a217015c0544d1197920dba822d0451a213ae602b8eb8a1931cac32690c8a213041482151078396071439e51058e3e03048425103878234ca880c7332196391287fc725040a04cc69b50fd938242bc4df4eef9dde24cc49d4e639e6a398a87dc2b91f2543e66ea86e11d2543de26784d518d540760bc8345203943d602d81f7034a1e0c0d150f388c6416a878ccdf0b5a3592877c5d1085a319a876c46318213a3e5f48bed1d1d2fde5fb8bf31d1d43ae1248e9a9a670ffc69950e98e6634247ba50e7890a121c63350e582c6057c39e50e3888e38b2870c72d1c961f2475050df826607b286ec9311bd5436e1868728a1b3337c102855ca1af11d42c94db78e4e07c46db8d80a18f1c8c21090c69aaf195c6ab50d58d06434e76a82f4a1a3174439650cf8ba61cb2866c05b0349432e30c872ca19317146c450c798263ac2862c72703e201fc6c050c386860d1484750c18e421a146a850bf83561d740d650bd80b231a285dc72701163f5285cc99303ae2652748c72b1d1e1d747484ef58b5a388277ccef91dea264c4ca898b0f1225fa85bc72f0dc636ba673c1f1030a07b2789c7331c761f0471f4cf18e123602811c07f215a3a926bbc0e71aed3b5e76b90229927324c8114f1199263c42680cd0119e1327e64f89529ddf3bbc4aa5023a0463c4a7cdd02315f931fe63f8aa3156d33be6778f9b19ce291285accef148140966778a3e98ff31fc8124cd79576335a847c08f211d42ce37c872ca163326c2468720a15f07ec39181ff0b4a1c7a856cc9b09161c827a1cb9f1e853fc67f8872e9ec307c403f81331ec13f4613b82b71fa13cbe79787309e7f1cac1f78f3e9e8b0e9c7a25031841240c27fccff90e61405609790149c4711d42d484c51c453d7e6488f5e9ecf3d9c3984bf58a66112479c4f4b9e961c9a79dc2751e753d66398826f1eb137ee1ff8dfaa09b37541fa509784f2425a82bc34920ad33de2fc8ddb0bfe33da6f0cb11162637848265053a0a61c9a6a4cd490e493d967b2872697d72fac5fa83669e633cc43984cc99ed23322855cf690e32172267cceed19f142a63738e3ca14f1bdc71e50a586860d1463250a38a6a38ea84fc345213d42863998db51c69427e1a3834306620d04632872f0e6631b43708d4d1c9142766da8e9aa1371b8439950999e6a39226c1cd830e5939a61ce8e68a12f0d0c7e750959572335a849c0411d013a1638f802d1d093d0e7a18fcea1231cb430286f71c99423e0488c64a11b1814399508b86420bf2844c083010e319264dc08119361c7a843ced71e21378e5198a3aa0db41b46f1873ca0eb41d43968e050e55421638f80571945332e7b48ccaa1072a94840d025156a31fa83fc59b20dd41f63548b129b4325146d08946a0f725140ba8946977b032c26487209773)))) (q (q (ReplayFast.packedGroup 6 0x16b42319241246e33a46188d1f0e5236243018dcd1daa0bec1478e5a9b9b1cb423185ad04f61c7c1dd90e11b9a04cc1cb828f22de17bc6a84dcd8b5a1c7c23a859b1c4a41e420f8d1d0b9e3732618cc310e5d49068aa81851c4948fe18f82f498770d0413d8c3b058a0b0c9154c3b868230ec13d872d08c638e46b38dff0df23b5419090e10e520c2c7c090ad0bde323a618c4ef1862390261dc3410e521224396868308c609ec71c83bb061635ec89d8d6723f21be464785ef21c130c66188c3b0ab148f66dd80431c5544fe091913ea47706240c58e16a47342bc2cd8e88a46f0b341648e34a46b1cbc30e8d1f09de3902657c3a7195d44661d19118995b33e46569178a467059c7304c8f8b5a323a673c07119cd48c635a8e5aa07314f479a9038a45f32446bd522b8776404c9168d7a9c730d0471c871f24561204384827b077635ec29e8f549bdf1c8409b812f18ca38546f7522b868209ec1dd8d7b1cb644ec915827b1ee238e438f859b077635ec648913b22e216b46a9522b8e4245bc14787289c070c8470152298e5e300c60384ef20ee3902897c235225e48b60978c649c730d0471c87090e520c2c13d83bb1ee235ec89d91f90e4212246cf4e398e52489c185827b243a0eec71c872d0e4248b45ef83cb069e48a2916cf711af604bc89d8d231bfe42b47b68ed517b61bdc91687c3220648aa916ce391b3e1c82915c4630b5a416a914cf6d1f01489e0208f4e99cf04cc1048ce6a44b0ce472d52239cc248860b3816d18d1487e29a859724354876302872ca4373a943db8e42a43316642408ea499a32674681515b8ad244348ad51b799d633d445591b7112935666ac8cd09cc713dc2738e62a42f2ffc27891eaa42b118c2ae52139f56437a908c3b70e61451e38f8895228d483e5339176a41b3c8c70390269a6b35346138d349dbf409c76f8e071e45482e3dc8e42a4130c2c8b7520788c639328efcd0d23bd33be13b8ceea40b0e7c07783ef06bd34168278c7522fd46561f591949907320c68252039c9a1f1c6cb502d96322a0c5848a95205948068aa85351d6947fe8cd8d22a0bb05f482e4ed99db223028fecaa519ad46fe03891bea3f709bc8ab4d018e4e08146804de79bce37928fcc073211547de85a8a52a3eb2a9c66b4ecf83223b3a8edc3dd23b547ce3d88560a3e33854845501d824a40728f7c1911a4d47b68588489220a1c828f5c52d1f061522674cdd50dc238d267dccfb19d140e638486e12071401e3e390069d47113422d8ea29abf3dd43d08d5ea3d31e8471a51e784ca422a8dfc1f3023e46fa8f2cceb1bd5478e533917aa3c30ae48efc30522dd357e15c8d5e9e5b2be45838b1b1be235e467d8f2d19d147763779180a3b70f6c6584eb787f23ada796ce0d19aa2c5458b8d5b15e23cb282fc96b12e633f482f4f0795322aa2813c96b1dc23c8c8b69026a363441c15791b0a28345040e78c0aa1c711ec8715165932626546f49164a06b2c4481a8b1299df0b0c7e74d77866e06046bb505197362e648284efb9df633ba65bccb719dd3bf677d8efc99e732dc77e4c83990633ca67dcc8319f545de8bb8f06a3b345dc544517ba2ee2a1a64fcc9f22f53bbe777917a9a0726e4681517992a245e277acef50e4d45c685691709b8342bc6e0518fa31e1c7a756c6031d59415682a87289e872e6c7a14f6182ee3d828ebd0610bc946de8db87269a5311146944fd1866a3f4280ad0150e49388e7118720998f34fc6634ccda19e33328eac18b00a206928dec8c1117e46f47d251d385720c247c0503788c640da8e8c3e11c69473e5548a8f152d37be0318e369b7f01546df5027a04e37ba71cc2650616452a5dec721177a38e28c6c6f9231947362968592a397267479051b1a36236b28e4ca8f152943f615c8cbe9fdb3fb487e4d018e4e07bc68051c7981a319a8e2cf9721c139be6c98cfc9f672c546f88cd51f6539b673687511cdd336e66d9178a2fb29948be51b788ea16b48db51c39c0e2672816caa52059470646080cd117d46fe10481ec9deb439c77a4ed9917e033c76c51bd98f643da8b0cf9b161133466dd8cd0a237296c52e911b22c140b666b9046a35f1c944998fbd235d32568be8c95205946ee856807f1c41417e82f8d91133946e64db8d02a2472c448918b12a36f14b42cc8ea6a36b253c8bc51b394c645f28d8c2ab220d46be6f58d92a35b06240c58c64a357069c3b881a8a353364c4ba4d6b9b263b9a706ce0d1ad5469e51e8a4ea34b2a548d1ca6322fa2a0a8b4d17f18f6413a82fc97512fe417c4c39168a3432a54841519f936643f276cc0d10e793b967728dee9f1f3c548238f8f1db13f4e393808b1fa54676588916b1625466e01e806f1e7535666ac84269d0300b4740511983fa0c6488c519983ea39828cbcc6717eb117c5fa5195861e321275bc3db1d6d3c9e7928f26a07b40f439051938e421a142318e2ea323039c74b518f8842130c68e4e799cf21cba888c72d0d0a44428c6cd3d21c1462e6e68d1ca00f1cb43289006a1c714ec8715189863a0c0417a50e388c2438a8c3cd1f089636ca8b8c475090245c28c2c6011f29306660c8c669d5b170c7564fb39af238347d95183888e3b128c0d0c920894076072901ca2ff264c8ad89949eeb1ccc15c8f749ff731dc6354c9d81fa39ca694c52f1d89) (q (ReplayFast.packedGroup 6 0x440c3848e391e863102927ce3919dd46363968d67231a3732620c72d0e42048c3dc87070e061c242d684631c5e30446b386f91c9a416c610864f0aee13bc72a851f188132be6578721064209ec1dd924f069a0d3c70a8e0305ea44ec690912d0e520a4c732524f84f6493c16182c52455440e88a8e5aa49f32bc390827b06420bc40428e3919de48aa657c341195e1c7c23a859b249e1f0c13d83bb245e3e742d68e24995f0d04657924f04f60eec9178f9d220609ec92783bb1af644ec6ff8ed51f1632bc36686c50f8638e42b98ed0a20716b46a94ed184f60eec6bd913b025e404c677922b1eda46b47688d3d21c2440c82d4caf868242b413d83bb1af604bc6638728a49f0d049274cc784f6489c691524f8e523c3c927827b0e52331c1dd8d7b22760eec13d872f246232bc38f859b08ea463c396922f1c72359c91d86f91baa0f94864918b083e344c635922909de170c72a8c2d1e8641e481b4d139a263edc76a82faa3171c7c23a859b1ac6462a927c27b249e0b0c162922aa49f1ca471c872d1ace1be413d9227077635ec0978463249d47be23a8894984b309460a4f439e8647bc9164cc7998e0b1c13d8e39077648dc1f0871f1c6a37fc0c5872d1daa3f7c23190e11f2e48aa605cc0b1b86397a663c2c7198e3bb47778ef104f61ca4657891d195a25e477c872d1ace1be43018e05151e0eec3978af1245e2d2c5588e390b5a118c5908f9d202635ec4d4812f249e1c7c449859b08ea4014921918f1c4a465c7ba907912d629f420f8d1d09823ff45198b0312e633cc4c68e01237240948af919f20be45644548e0309564712927cdff1a463b548e28f6c9cff040480a8bd997b239fa663cceb19ea22a47c58892a3171c7c2cd918a9c7309ec71c4ed382f23b4a714ce290f6e389a5f9cc651b963b4a86bc59b21ad38e671c873307761cb43028bf30dee331c890924f1bde0cc4397524f8e6616049278dc51c91331e1dd922f17e537be39986e10c0a429e399853d214d49660dc81b31b4d2fce5f983310e522fcc92c8def077638e4663871f24ba2fcc394878d0e6614f49294def8e42083c0218235064237bc797525388ea3d541cb4bf3a4ba331c39492591c721ccc396860517e638e4396925d0e66331c3029253224240225f9cbf3224240225f9c3bb1c721cbc5f981050e66181437b87210642083c02187330dc21c7c2cd83bb1c7e38f473386910d1e40846aa841f1d6234745de8d4902e645360b58c68a4a71ccc38f859b0a7a3e7490d525d998e1ca492c872d1e6238e439987c30c0a1cbc370925d22421bdc724525d9c721ccc397871f0dc20eec89f859b0c0a3da46538f71246248a492e871f0b363da45ee823322e2494c6c4525da4ba1c7c2d6925aa4bb1c84021820f064237ba663c72924b238e4399872d0616331c92e8331224238e4399872f0dc249643968605229a4022663c72119ba331c9138721041e010c190903d00c60eec8974cc78e5e1ccc37086050dee14f471e4cdd8e12452a8a6c733229a1bdc724525d8e523d6492e504da09a06b41fb8bcf19ba331a92ed25d1c721cbc39986e10e5a181437b853d1c79497671c87330e520c2c396860507761c24653914b025e49748568f6d17ba37fc76a8be8a4bb38e4399870907761ca4653812f24ba396c1cc829107461cbc918913f0dc249645f9922706161cb43028f691a1e3e0417a8bdd1daa0c7c9158cc9176e2ecc6e7923907ee48a48c084f31c8242dc60a86c31f6e312c6a251818e6641341fd918122112fa639687331f9217bc6474c4b989641da8c0d0cf1f9141368269180a1531ccc29a90a8a34b42048d28aa497e72fcc5f4912aa4bb0c6c89c8dff17ba3db28c0c73d220e07d40d44ec1880208447604cc3979e068a895c10506d5496671c92590e661cb437b853d0c0a1c2471e86e10e5e44ac89083bb0e521e3472d5259a4b21c843968e390e661bdc29e86050e52330c39783311eb1330e190873307761b847249121198646046bd828f17ba04bc70a82f4a4b349643978f310e51496e2cd84751aa5496639684631c721ccc29e86f7206e16b430283bb0dc23924890868f18523df46bd90e7025e354c2cd871f24ae37fc5ee8f6d1c120bd292bced50642416a683cc691a0e00ec150520b8266482c7ad52559eda0c2c17e5253982e347a928c20f1a6d440e8679102a49f32446be524d8912465e29685ad1eb5345e68b9196a45b04dc916524b97922f4c654524983b207546344e3984f638e275bc3411d6d38e671c8bdd058a0d049155233995a3fbc8da5141a28248cc6055247964237c2922c0af1b81305e2108d1d182e3ac271cc34104f638e4390872900860eec1908d7b1cb604bc143828f05422f6c8f8518180860eec8b78321051e0a1417882a1072e02240428bdb245930c62ac87bf0ab541f683e8b109b9b062c7684c3b87fa0fe46e14f8b84f63e2a71cc3bb1c7230ec38f8dcd246e2f7419c827b058a48aa91bc3e1067211d42cd923b9c6a48ec2d692429b9b37345ee82c5068209ec9154dcd9b9a099c3944dcd9876373471c83bb0e5a180438f867b08ea166c8c785ad08c61cbc7b483412462359c92186f907fe48dc6748c31230137361a08dcca48749046488d7a9b9b38e46b383bb04f61cbc9188c3b0e3e11d42cd918f1ed23d7c1ff90b30e5a) (ReplayFast.packedGroup 6 0x39de73b872e991f323c390525ba4b61c9a90cd2190e4d44fe89f87309abf357c39951ed890247b28fdd1fb0e61484690886b697671ccc72387cd1c7535ce6b987329d9f0b047674e679cce1cc28f9d1f30abd3b4e19e8ed29c5338a4390506fa0de1c9a7a3c27d1e8d456e2b5915aa437486c39350e38c0e438a5fac60717e93e267c48a9e976f09bc8f04cc9974e2e8c7e24be9975a2ea47e2512f9c163a228a6c443229940f63988d7b0ef6396a5dec39d1cb53556398833b1eb1335e66b8aa5154e381453f8f289c7f1cc471d8d85a242361268ecd1d0e55450616f91409e5f48b46c34f219e421cca60ccc791c353666395823d1b31412683090491e9930ae6158c18a4a70dbc3bb836aa4bb3cdc87d51c784f64522613cc27238d371676a86851b7a0bda75ec1c71d7948161988c691b7208ec9024def87fe41727c4caa120ea3e228e2c1230e45457e395823d1e7d380605980a89a3b08cc7574e638c2e18547318d4aa4872fdc747836a995b01640d3521383e2484a72fc72b07ca0ae47574e718ef239c28a4c30922913f7e7ef87329c5738ac06484be989f1cbc27986e3189d3e5e39987090c223f7e85387d1201148de79a8732a45314d4689c6e31c91302e6fc8c0aa3171cc4097834f194d30d6398839d06723d3284ed09d18c93b3e0298ece9cb313cc3718e58978f37541f28e469a2334441b24d759aea32e43968d3d1daa1bdc3088e4a97872f0c0d18bd1178e352261ccc39186a32ca91dc6590cc21cfa70fce1f0dee3ad26f3cedf1bce3c8a7c5c22f21d534e63978c69047234e2743c71f005e030c7434edd9dba467a620c72d0d02360a7a1c1f503a606a281dd03b1ae9341e76a8e4a9a9f31246a7514185ca370a5e1cbc317963522826cd9d0e3d331633d8cc4a19b07dc8664e678776099c733512b8dc63cd436e52339dda1c94499893b2465470e4b9898d1f6139b60b587249e831c8c1cf80ef1e82048c7364c9d847a0b6a6d6cc691b5a32725eccdbb17b13b7667a8eed127646d44ba8edd2386364a670c34506863db2768cb191be23b428fcc30923f139fe39983e1066638d2630c5ad18c139961d78e64a47b1a1422c86489cdb39b43914c0b98ca3cdc8964d778e620cc46bb918d9e6e3df25f9c4851ec938467088bf2a3cf1cc419883b51cd53b467758ee919f5453622a8e2c9d1b2e5c68480551d19481e3968683240d3f164a289470e4a3f148a64ee38e520c147714f218a7a39128b6c72703063afa7f6d1551d7d440615c9100a0bf18143964e338e4e07c40bb8e329c9f19e47274d9399ea3bb449d91b51bd6364c82f896b1dc23fb48b68f20a36342b403f8d5299df42e48de51cd8912473271cc27b1c7139de07683771ced2f260998e64a32b0e6c0fe91949c7338e419883bb1cb638e41ce872897a72f4c5e4815a9a77075c0d14bd997b232d27aac4811ea9387e37c872ca39b16b48e64caf8d06304271cc72f1c721cb439986e1195e181485350d78b5a14f486b51719ade3c2271cce390e3e1ca41a09171195e0eec70f87bf1eaa35ea70fc3bb245e45c42cd8caf1ee2387a8b8c3bb215a11d4240872122e20c8489d82c505ea35ec6da8d3b0526399271cce390e421ca48cd8cef173a2e848d84cef861634848fc4cc7a35a43a275bc2151be938e61a087291c721cb46578eb7198e12243418cef0a7a16b437b8d9f19ce3b42677c72d198e1a0c24487291c7233bc1dd830b0e5a35ec915913b00f2479c8c685ef191d331e71c872919de331c5ce922a9d6f489c67791ad22320c2c1dd82c70c0a18041798dff1d6e331c8568ed506360c7c605812f0b5a118c91e8e7e998f3db46634c11982230828d8c34f24553e067b682f2a32f3f0488f8c6a9d83165c2798e549c0711348f54cdd8b4e325a927cfbf230e3ff2798cddf189e41da657ccaf1e621ca2657ccaf0e66493c86587c30e5e1b8466e91211c921bdc3964cdd995e1ccc39786e119ba1c7c2cd924f21961f0c13d83bb245e440c8098d7b1ece04bc686872d0dee3924348868f2042305c701841f21c63cd2701cd631ca6347c34c8d889f9f40a48da8933127533766578733249e432c66e91210f860cc439786e11c921bdc3964cdd995e1ccc13d870919ba1c848a5830b0e513376657873304f60eec6bd9013249e04bc6868f9d1cb6432c38487c30e523d64185872f19ba3f3c36186910d1e439c7018ec102460e641d1830b025e0eec13d922f0e66465c2d68d53215e3e0415182a5236233841748f6d17c244ac88483fb037a06e4826809500ae45046834ce1853e0bd27c0c72d08c6432c13d83bb1f021cb476a8ce10bde3f227c0c2f51eda2f8415086852479380e39685ad08c61a1482d4fcf995e1ccc3948f590e5e1b84927872d21961f0c37b8e48a49f493c65787330f861ccc89083310e5e1b8439686050dee3922927d24f0e3e32bc39987c31f3a166c13d9171077648bc7128d7b025e1c2471c8fcf1c0616b4390524f995e1ccc3848e39249e0d1484b8f6d1c123e02927ccaf0e661c2413d83bb1af604bc71c8fcf1eda3e041858728995f0d04657827b0e1219a433683bb1af61ca4787924f227604bc72d872d1e86010c1908e1523e20a2c18082a1219e359c62090cf0e5a359c37c846321c1310637c90e11a7a38dc1018c3a9e870eec917872f1af6))) (q (ReplayFast.packedGroup 6 0x1cc294ec60f25394a46948872ca31b1b848c64ecd980e3b3276ecedd0e6148a691487329b7f02146df4d8d9b1a1c828c1c60d23053ce622e853b1e71374e8908dd2a30342b48c051bf8e5a19342e68d82a3ff09bc8ff51efa3de22aa70cca33253d336e8908f7ca5b7352c3964cb79da6457a66ecef919ba32da94fd29f123e40a477792db1dfa336c94f872325b633cc4d48efd00661cc409383a71c3246fa66dc96b12ee336c8e151bf923e40a477787230e4a336c8df92dd115233ac8d752dba53e247c8148eef19b64b6a94fd29f1266327a94fcef1253e46dc4b58ef719e63bf44d58fb1236e1cc47b087249f6325fc7d88d290e614a7e4bb8ef919e63bf44d491c30e4a24cc94f87311992447c7b0916924654a7e8da893b20523fe448e523392fe4a6a896c02d026209c489650d199d63bb28afc72b1a1a457a694c7251a52466c10490d119ce1ccc104919b0a5a1c249198ceb19ea4a7c4558895242616b46398f6b20c61cb2868c26f2426454c5f38f7c9a5322a46759232a5bb25e44ba915c9def46dc77b87311ec21c928dbc96b0e4e26a42cb8cf325b614b49198ceb19ea46dc45588a9112a16b423a8e250e621c9496e8709061601cc137916f25a2432c76a8fc91a5243447ae52dd99221ccc398826f1b0d381e4bf8e0725354b6e77889791df13ec64bc898b1f614b6664f896b1de225dc77c4ef792fe3bc477b8ef91c0e25ac4bb51c59c724712906c6050e5941363938073215a4132770cee1241936fe15d8dbea5af328c39452d584f6452a969c5230a4e325a746cb9d1d194b46185826f05e940ee9418c64997332e476a903aa59f09bc69152cd97aa369a965ccdf040a3d9289fc731076a44fa964c7330c0a1bdc6b94e9781c603e41a78e96a47f09ec91f52c79c1600cc72952c588c61a0c72552c39c861ee47124e0f873e048c70752c18e4e01c47ea52bfa242329a95ecc911a6d350e6a1871ea5772c4458986af070e3fec39192b99f7a1c9264acc95236549e61da9278a1cb1c94872812319514ade8658732997f2e745cb8d0d197d45ce2cc844f22e54ad61f28f2586820f628bed1b322fa458c7924df586520ef46fa52b39e464ac6664911f22d1457e395831322bd4aae39592ab235944c68988d1ca55f1ccc30b8fdea307150c8c1528b8e4a1c9c104928b1ac94ab62318ea09cd71cc40918e6a990b0fb40fc8307190932d61378396a0ff1c9c240907e9a9b1bdc6a68e449ff31cc41378ff8a0cb230445f907320ca44ca854c7330c0a42a2738ce7119693b468238ed0a3e30c148f852ab86264a0a7f9cff30e4d456e8ad92158dee4852954d1211ecd3e261049212a21703048854cdda38646e291ec651247947ce8f985af19b9326e64d8730a5171c949459088983330647c44f018e46107c7584f8186123e0277fceff1e02458c52952a78d0a1cb2936c731077649b26f5ccf51bd54a962318685097d485e2cc844f0dde485a81bd0b3206d38660ca81971c314a8e79b8dfea1bb33ac86e52a1927646d262ec30b1f01318e6318c5318ba1cfa94fcceb19ea22ac23b88949d3709b474d50558e5209d482a4e2b8e3e38ac754529d8d021744725529b9316268294cc6a70d561cfa94bd1c122d14a567ae90d69ff7447c7fd5293a26646ca93fd27f0e614a0649987250e46247c9404e478a7a391a8c6cdd522ce3aba93fc3bb04ce44fa942d0ad250a022c93a808f03c21cc493f918d0e4940de64581c1206d32be39085ad08c632ba947c73107664a3a6c5c73104f6362a948c4630d063122947c27b1af54a362d68463185d4a2e021872502020f0465a4fa79c0a3e9a944cd0d1a394a1e0b285210e454a168618730a5071cac02d83e51a3938be39084c70cfe38ba7a9c7330e1218447a952819f7a364a93fcdbb20293f5e1ce8fd6a4fb14f481b4e699cd21cc2650cca106fa0e0c6584c33986630dc2a44fa1a07a3e846bd4f5582663d54393527b81fa0db293cc3311c1d3b465848f171da131662f88c590bed49de3928137007a494293ac7210d0a323a912c73104de4892939c6050e5949c67d590c4a44b1cc41ce92249d473e0c68f8ea318d549be22d86510c9149b63988e171af53fee7e08ffb1f893fce0c28ff29a4b455429a8d24a4d71cb42e790e0a407480c3964c759c3631d47c44ecd8e5a347c2e786011881387670e8ecd031e3cdc72e5269a4d21cca851cf35214549a679a86e31765454e1379152a4cf0c7417f82f6a4cb10742148c98a4c72fa46234d4380e63fda930d2611a85374e8aa8dd2a4c3337c8604fad8e4e3eb48004dd3879a3912848c27b23f1401e396845b0ca21bdc3029007212147a639991e91ba5497e64581050aad351668d8c3498971c8c7ae8e52a0271cc413f90129cd71cc41da83411cd542de39883451af5390689d8d86a3f30ae48fc5181a15e077c6a94edd84de44fa7fac725076a3fd2771c72904de3b8a76dcedb0e513a760918fd6995b0fbc6564e778e5e39d43c68e76a3a347443994c038e562ff46018d1f0c0a3a7264fcc9f128a3bbc814891f123a1e044a34ccf8e3e382c667521380fe484a60bcc170e4548d630d92349bdf0d046f74ce599ca3b72927d24f0e5548ae9158730a42f301c90b4dc58d02371272cce590e5d494692887249d1b062c7464bc997921cc290fd21f0e4d) (q (ReplayFast.packedGroup 6 0x1ccc37b92289f8b0cc47ac503fa07e3dec398812325d61c8c2cb931b0efe1ca41378fc518123d127e2d1211cb540fe98f87330e5a1bdc9144ec38b5a439c7ad4e3b8e621ccc37185350e1237f471d8ec30d2240fa7bdcf7b0e46165c396931f0e663f1430a86171eba1814395871f2196304c96587311b7634dc66f91b11a161ca27bdc731076a3b743944fc598264c7c3968fc50e463dec39087310e6636ec21687ad1a6e428c6a391210d863cd422f8e4b219e06f48844d478e661bdc9144f7b8e6236ec9284fc58e620ed476e8728a5971ccc37185350e12184437b8e3ca1471ccc29a90a3090a4b2c69b4c0f94662f6a609cc130e46303c2d6931f0e661b8c29a871f085610b43d6872d18c21bdc2318fc51ef649a4635805b0b9e31249358d4721961b246cd8c4d18a235747284c13981e16b498f87330dc614d4215842d0f5a304c3968c610dee118c7bd8c6b0b9e31246a386c91a96313462884eb1c1e3aaa735cf352591304e607842d263e49a43964c0f8e3e1c8498f872d1f2e01cc7e287311b76303c39452698e6614d49579268981f3d3c6fc8d0e9f8b1ccc371872b25924bb43944e0f8e620ed41988e0ea62f47147ad93170e5544368868fc4a5571cac0c48d0925553f2e5888b1320fa3ff43568fca9f1f42545a58f8ea63f1c7c394931f0e6209bc6dd8f4f231639049679209215a1c842d69314a63f4c7c6078c130e5239ac39185971d6232446fb4e6b8e620e9c735531f8e621ca46fb81230e4613cc2cb92eb06820ed49268c091ca609bc91852efa5de1c8298ecbe92379386e70d9082a637304c6078eb09ab31c2490f4c09981235646675319876a32d61a08cb49ce306f40e08e70a62f42b48e94cb5824632d298ac52d26254b86391891d1f824b82989c7311eb637da988c27b1ae147768be8a829a5324ec694517b8a5a45ea987c27b2605450e53f91e2a01b2e845cf900d23bd3a8e8d991d8a18f09ac7a44eb787fa0c9475b4bdb94762f6a68bc42d1a2d39e64a2894702ea3b628bdd17b0e6239e4091859925d6431c09b812f0e521cb475187310e52450c98791dd0e6239e43368f54a61f2edc2d687209d471ccc7518d1d04de477c2d687209d471ccc371872309e61664395844f0c0a43248f54d1d8e123d528f0d1a91cdd450e8ee917b0e6239e4091859925d6431c396872b089e180430486050f920d04398872904de1c8c279872b0dde15246b390b30e561bbc7c1854d0b8a49ac76a9142a3bb45ec3988e7902461c8c2cc92eb218e1dfc394872d068209bc72d92311e8a3b048ee91e10e6204dc0978d2104de1cb42cc81230e464bac1a0877f1cb63d149188ec123ba13cc7aa87091a3a166422786ef1d453476182930107ca34728f0d1e10b5a1c8268ecf7503323472751cecd23d5477639591dd089e1bbc24b8c3321923a8a73cd17b0e621ca4396826f1cf237dc3944e798e661b8c97686f71cf248a4696872b21960c148b785ad0e41477639591dd089e1bbc61951dda3ba1caa8bdc72f0e621ca41988f5897b72f6c8bd4e798e661bdc7824cd59e6e35f26fbc731068237da706ce0d16423352931cee71e4628cc3948f2724c6369264ec3ef193936e63978db91cf14c3690686dca103420457b530b9156409a984cd9122693b4654b8f0b1552421c84a8ed0a60f25ac831519987fa0fe439e5137826e1c927f5c59b0e3e3fac18492389ceb39d489b4f8780b63e1a883d1072331428e8518732a0e741cc7e253059c0e25ac8e153038e620eec81e53018e6646b46af52ffa2aa357a96bcf51093e4b5a8f3cf5b23cd4be697c87289e7f3cfc39552fd8e5a1a147e452fb9ebe496a97ccf0f0e494bde6f58d6b1e46291c79390651b494bd636286c724354bce13a81371fad4bc61b387a106d54bbe2d690eca5db448465383b50e61330e5ea8cc2a1d7319468690eaa5d704e4392520984de482275dc72302460e9c75d52e996221ab45894cb5874e32d2973c7331a963f7a6edcddb0e514b96907916322ed4b8e03c8e5ca5c347946b5517ba3c645ec8b1d163149d2ef619883b304ce2ef2646cd3f09e61cbc1ef8c8ca2f31cc479b8d869cf31cbc1988e7899eb33d48bc89331bd53a3e76a82f4a35f1cb423191ae9d13067c0d08e889ce339c43924bf797ee3a3c1b352df8e423a24054847509923632831ce6f226a467c7b5cd911cf542068408c7515493cfe1848f3ea4671c84454900519fd34a68da8fef19d53ec66b58fef1dcd340608f8d009caf0fbc87a4fe98686092c7f4518b8e620ed48c552dda5ba1c9a61bc4ef186e395a77bcd0925693b067608722a36f196c63552b587fe05f495a51af8e5a1a1487052dd9eba41fa73dc97f1ad5337685983ff245133ae67591791266479295cccf923524ae448e4ef39de633726f6d0d11bd945ee534917aa3b329a48ec517794d245da77fca6723b142d685a8efe97b742d452a5025a04a3bfa681c99f1a05467e4cf919e993f327c4bb4eef9dde25da67eceef12f13bc67778ef0a2b3456467e4ee7a2b23b9a67cd15912e933d667a8cf89ddb33d47764ceb99d633e270ec0711c3932be657872ca41704e4905504d811641326a6cd4d0e654ab676a92ac9faf0cc47eb4d459a8a1cc260bcc170e3d3a5e0978e96a58b4b143964e0f9c1e1cc25f1cbe317b60d8c73d5279a4f2) (ReplayFast.packedGroup 6 0x35bc7855293a5262a0a65acbff236547ee8fd8cb521521cb43779121259142a61a091fa996b1cac8fd872d06820d14670852d1ea632d413d8e5d244e1ca265accb521521ca265ac7230e5647ec1a0873300b613cc3968cb50e421a14890852d0dc62ecc38087051ea63384198834506864c4c08283b506121ca41378d0f18ba31b409b802d1e9e363c15e8c9b1b7633746b98daf1cb2313c3788f691cfa2fac69287210bfe3dbc8b58e230b523a247fb90111d2a2eec26b819d19ee31f46d64d259a4a310c85591d71e3e179a692c7210d0a34947d490cf0c76315c1b38e29197645aa8fdc72923f61cb465a87210e5238ec342826f0e46380c6fd87330c0a3d641da922f194e3cc437b8fb69e631c8c2cb84f30dde3cc429a868f0d223b0a6fdc72904de4c4c1ff8dfb1c8248026fdce3b0e4613cc394826f1c064c4c1da8dfb0616165c7af92c71d0634cc867872d196a1c847208c1507fe05f47b08d67194a486c97a923d0d9641c2741c729073a0d4c7414e3b8e5247ec3948e3b0e561c8c399826f196a165c39083b51efa48bc6538d59026e04bc68785ad2361380e88a8f4c9c774c4c39582b92569349634285f6996b32d48548728996b32d4377872d1a4a38ec89092c89c771ca41378073196a349471d91892626407c1da8723041e3d347d0923107460e647608e03219e494c8848ca107f6370c0b791069c0734943998cb50e521cb41da872304de48c47d084f31eb201cc71d92d11daa181437787230b2e30547018d83223a47ac83b91169c771cb439986050a6a1bbc71d87091c7d3496394826f1c824c4c1a087230e52165c185872d1a4a37149048df7025e438490550a984de44fa65ac72b0e521cb465a87330dee3e5c039826f233648248068cbf057a48b49769228996b0ae495a93138e5a4c4c65a90a91d1e4c643944e8f8e5a4c4c65a90a91d1e1c848e68f7b091242b4394830b04de390417950a98e661bdc8544e8f9d1e4c643944e8f8e4613cc2cb83b51d6e0d040398cb50dde4c4c3968729061609bc7af92311d824b1c60a8e531c063a3c2cb84f30dde380c394826f06160d04039852d0c021a047278ecd18d63e0c8f58c79242e30b428f91f32232350c65e8d83018e03146508bef219e30ec1b74e8fa4123a3c8ff86092276040488e8c6b1f7232a265ac72d0e5632d496a872121463e5c9268d8aa5ab09ec18492d523f23e5a65ad3130e5a32d43909269196a1cac8e693190e5149a6934842d090e49d28e6c3410e420ed49898723239a09bc39451cd8b2e14b491791cd204643ea65ac72b06124c4c3968073196a4c5c1378728a62f45bc87d82bd1fbd32d639483b50e5a3e5c1378cb50e464c5c72a917b263d3956989872d1f2e0ed41378cb50e460d042cb922f262e39543398f7d20dd3956137872d1f2e0d041da8cb50e4648c42cb922f09e61cac2d793130a5a394c72a8c1523360ae43408dfd0922123c240912b199e109c78e872b18b617c48678f49260137f6137872d1f2e4c4c2968dfd1b0d4c5e3968f970b2e14b49058d86a14716b413d83b50a5a1cb485185ad0a5a0d0498b928ea1471ccc37b86e321463d6c6bd8ce1224240ac72450a38e6642b424284872056428a989d3131c322fd470c8fd70e512fd63958f7b0e520c2c137872d0e422fd437790ad090e0bcc8b9826f1c8145ce73587329ef71cac37787210b5a1cb4231868524ea4bbc6c68f7b092a126424e921722e6347c6ee4fd78e4216b43968463076a4c4c296826f1fae42b424284871a1643ec7e24fd79eb649d47eb8f7b262a1ccc76e8c6125da326c3918c4f22e93f1615e87330dee428e79a92289c3338643944e03980a380a70cc0731fc60ed45819313156214b4396826f1c32466c90492d1151e3b54851873316921bdc3718edd1f8a432c5908e490e46247457891210d1e1a4466d92ed0b2e13cc918922f205226a40978ec3182a343c455872b14fa33ac70290071f2a33f47fe8fc1242e381c49988952372339476850a384de3902989c72904de1cb47cb830b0e1219d42969319076a0d046c393131c821c8c7d091031cb604dc926857309e6394c60a872100e60bf418e90a30dde3b346b391eb187607d465e50a38e521cac1f292ab23d14b2e6dd92caa42312242d68f649beb0ff410a8df4a2571bdc308912a98b7316c908503ba486346297bca4714664bdc3944ecf8a9a153c72550e18aaa154c1a083b51a66433c870919b0e563b3c39583131a1240ea97bd2f724c73f0493152cb8e4212246474c958856130c95250558e5208f482a5065a366419464a4fcba0fa4ba465d8fca9a6f36ec69b4c139b6a329a93cc39d24f1345e9168df89bbb17146ee510d9f82447c88651638ace157a77fceff22c64762604c8c109b622fa772d07d25d21cfa768d0b5181e35bc76850658e4222ac8328ee4a4e728f45278c94a43f26542b48992a07f2eb45d58dda97ff2ff45ff911a97472e8c5d28dda9ef73dec3988123263e1ccc81f921f25d61c8c2cb871f24e61cac60490cb0e52342c2d691b0a43f40fc98f87330e3e1cc460490cb0e4248243944c098e661844396503fa07e3dec98f87310e6614d4604868f0d22439c7ad84b102664bac0918723243e1b0c38f8e3b0e5a12bc72590cf224204dc097872904de345c3958d0d218e3e02604d31f0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca4132872519b61814844871f0dc239243988f71218604cc89e91caa11725ac39288931dda24cc7f78973115248cc98350898e62099c3938f7106864222689c7330a62344a94bc72b0e4e1ca41328305252e022c84582b70576406a94bc7290e661cb4393872b0e6242f413283b3252e423c77f871f0e4a04cc6b28cdf23953c4e6d08657232d472e39091cb25f946ae396873323561814393872920e61b84392873104de336c78951ab8e621c9c8d5808b1fa931d639986f70a622e8a85ec233212d46ae39587250e521cc413787270e5a1c8434287330e3e04cc7be8cdb2186359466f8d51085a46ac77fd0cb1dfd46ae3998fc91a993bfe3088d0a9bdb37b43924eeb86863df27ffc72309e63e849188fff1fe1419639490890e49375e455896b0e52224c6f38dd720c942263938731026637e48444f07948e3c1a989c731076a04cc1988ca6a4933cdc9244cdda516421c78b8cdd152a448c83a90829f8f28ec52791b315063f1c9894df19be23baa983d3071f7a4562785caf11e152e8e3998ba31c89313e7848c4ea40b30647cf4cad8e66438c73552c98e661b849644ebd81de3af4656920498ef29fc547872d18ee3bfa924d0a51ef9475e13d83b523ae446e09790b698ef2c445898fbf22460e2463b911a99ab3b4c66a4c0992d622ac4998c090e492e8e3e88e3ca12f0adc84b503fa07e2e8c836924907d242fc8d580e9217933768e48a9519b934d630a8d351a95446e88d8c7523662a0c7cf8a95212a324c72c4cdda12a3372785d1e31e153e6639390c31f314ace6ad8af0a39347245d9528b951e3c327bbc7210d063dda6d6cdad0e59406e393872520364a2a7eacfd50e4932d68078cb49dcf25ac48e897f1dce1c8c9599026a31f1c7c23a859b231d422639390891fa931ee7ac83310e6134c66988c96a4932e8c924906c9f931cb434286151f9141ce394872520e61cba63ec72f066232aa839c73106623d627d9c3051a1a0be2692c1b1036a42fa5fec6f71a962ff469251cb8bde4302604cc09180a3ebc8e5891d11261c7c9708fb2a2d304cc975925a9f4f0c747d34c09923a224c6f5896b19ea25cc4c3872311563024664911f221a45a45d59073239530264498deb12d633d44b98987181133b6398922d24f136b630886f7240d39b65d68e6d1b5936e6397839d1b7145664b5891d19ea25cc391915919da44d4807896b20c644d465acfaf22193bfe77f8cb518f930266b58c089b2725ac4558ceb12e6261c39088931b2644d48cf8c7b22fe47047734e6f92d639bc7b54d9399d625cc449871f130e44d48cf921f1f6532766868c9ca6231c241909310981322ac39088930e3e472c6048d929e3f3bbc7784fa785fe0bf277fceff1f4d475e1908e151ae13e9e7868beb1e2e3e9c7cf5233912648cc38f4de792d6224c6f58d6b1bce1c7a8c3d18718d542ae4b592bb1ad6472c7d7900f20693dae6688f6b1a0539ae3708e6a9b5f36947944c038f5e300a6bcd27315054c3679a930ca52f04ec85b4c0998124a5a656c1c91959379e6f38c011af139668418cdd22c22bc46ad8e5899bb2bdc66e904b210236ba621cba51752448a6d2ca331b49412e5818f189e5b2c0c7964bfd980a2ff439686f71a96116c60e87c720953ece6f28ee69f373e6c7d950fd84de43f263ecf0d14fe3c5c5f58a831f3e46cc5d18c189af325ac79192971dc13c5e5478f0d152a2ecc5f54f058e661bdc7824f07a3ee4b92785cf0b2366421c78a8a831e363c1c78b502f8e4222ac7f19158989f2a5478391fd1e22313a78bcc83212a3c5a796cf191e59399639883991cc943b634190eca10b3fdc842902e9fdf3fbc67a4f859f0a4bc2839cd6b20e63ec2744d1fb1fe54ba683e92e91f961cfc2d58d8c9dd73bac7444fc796062a3c6078f9f212a324c5418a951f8d450654f914115414c4e54a93129bc7378c77f52e59bc64b927e3cfc721062bc48b08d5b1af14c4e84193129f8f2a3c3968b03152a2ecc84a91511e3242047e351f5960647d48a88f19236a33ec7168df116322c6c5888b131f7e2c1c1c48af718ea31fa67bcf2918fd35e678a8d78a1032c0c58c8b1b16222c4c7df8b0707124202989caf326253a562a985551c95390e66f82091c8547ee39891fb0e5e1ca41988f58a4a7092c9294fef9fde4a827e3d1b51f8d3a267168cfa9bdb33ac7f78deca6272bdc9894f8f9e123e7c8438f8e9af346d458c8fc79f8e33ea72ccf191cb136be78d8dae9e2f454478b4fc79be238b2989caf30e5e4c4c7e38df11c5a33ec6bc8d5b208d388e57b9312a2d728cc8124d25989231aa7e4c5d11f913c5e58c8f1697d7421c84a8c4f9e2a454472ccf1b163236be67d8f179be23ba263fcaa518fd3e6e7cd8f1699bb3e6c5855047a08e3c5a989d04716152ece54c8aaa9e1b2a5c7864ef9952e2aaa778cef11df13c6e5a48f1a9dd32d2477451b596963c6a775cb4b1dd538b65a58ee89ea33d447164cc7998e1cca797cf2f0e614b8e5ce92e2a4f349e4398530fa61e1cc27c3cf870e5530de61b87229c83390439850c7856e431a961d2c30e4d340668087269b6336c43984bbd977a1cc274bc1891d2d456667c9158a57f4bac95f4c85874a321294ed29d0e593b366008ecc99f333d467c4d2f857634ba64ac5ad08ea32528fdd1fb0e6137b66f691b4a153) (ReplayFast.packedGroup 6 0x1cac7028a7d11263bb467a8cfd12d6470c8dc914523c63e7c84a915112e63bc46798f031ade3c248438deb20c628ec52791b315062a5484190811e5a2bdc7958b071e523e6c6f28f269f8f2a3c395872d1c0a29f43988729252e37dc099872702461c8c71c8a471352224c776891d19ea33f47788c3506820ed41378e5b026e462c6908a3319e645bc1458a5b1e0635bc78483991d6e0e8c18091651eb22bc43978ab116422c0c6b383ff12fe4c148dc91451f8e478c89a8f8f130e4aec8d489331bd530d6547872b0e5a38144498eed0e621ca494b8df70246247467a8cfd02661c9c3918e39148e1c7c2cd89a925d60ed41a08b2114fa2c0c33d86810902180483f87030e0e3b341378709186a440c3978af1182e461c927904f1f82485c2778c391ac625ac4998cb31bbe107c4b991c31de637ac519851f0a3a46e48319145192e45ac6078a3b25ca360c6d98f9f1e1a433c2e88c2b1e2234cc7128f1512fe16b46f88dd72059461e8c3872a9bcf25fc48e88931bce39e47734de5a0e6224c38f8fbf249e379464a930a9ea744748cb4fc7951e45148f18f9f212a324c7e3529796061ca438f87330e5a4a5c7a9907324fe1c243e187050e022ac43988b2104de1c9463d913f15e21c8c48e8f1f0e4211d460186f70b5a118c8b48e2f25da4b2453f92e90e5a4a5c39487330e4a49fc38f87311e3e1c84384826f227e1c8c2d69169076a42dc23186f7180611d43e191cb250a3bfc6b88d0f24ae010487f51cb8e4216b438f84750b361ccc6a9850d0a1e352c8e552e98d0a49d49748dbb085a40149428eff21fe416a802ca470e3e1c8423a90051152166c4498eed12d63bbc39289331fde470c83987331352354c8458ef32372143485a8f07181e352c78b8d7315061b7c9398da11dc1300e38f92971e3e1c8423a90730e5a1cac93a842d19593c7e4998893252e49fc39487330e121cc41378725227e24746f58eed1ea625ac7778fef238625cc63d8af1076a2c845588f1f20e61cb4581871f18060c14547916f05760adc91691d71b6235ec85b8e651816291c1d190a51c2a0a346368d8f24ee46246b88a5b146625fc1928efd195a261c8b28f0314fe33446b7914523c64a2c66e8a832366293c51d90ab18122fac64a920498071c7c94b87290e661cc41378725227e1c8c2cd83b520e61cb439586e10c0a432437b8cad2592438c832847f083e143c8908c172206358c625904518d61a64601527fa4fe1ccc839872b0dc21cb494b8605214d49fe398872d0e664a5c8398fdf0e5209bc93f83051f2e432c8b7527fa0e64a5c396871f0e4249fc94a8722a4c7291c931527f8e5a49fc390871f252e11d48028933246622a47a9896b0e4a224c7768fef12e63bbc8e18a470e523c7c8398b03190a3ef47378efb22d6413448f8ebb25023c1c8fb91e71352409c51e8a4f184e0414091872108ea0ed43998fdf1f2e49d464a8f3d0c0a2c845588dbb1a6e2f6460c919d14fe3654108903f1d7a3c2a613c7210e661bdc29e8fdf255e49d42d6927d0c2a309c71051e78e664a1477f8fdea09b1c7c94b872120e64a54396527fa52e1ccc29e872904de41cc94b872d0e6649fc391904d252e1c7c83992950e59413639083211fbe4abc30a904d20d14a563998fdf255e185494a527f8e5249fc3924f538e521c946b0872f0e664a5c29a871f0b323d4c39586e7089e1ca4398826f0e4a44fc39184f30e5a181486483b523ce1ca4392913f0e464a5c396871f0a1e32b28f3d1e722421a3c34892311ffe40847608c15229a30cc63551e78e6614d47824f538e523d4c8f392970e5a1cc4137830522de0aec15b873321961c94676922d0e5e4bb437b92289817302c3984f538e621c7c94b87330a6a1cb439487091ea609bc90c8f7d0e49486639892190e4a0ed47d04d618e620cc47ac51e78e3e4a5c39084750e6614d439485ad0e62479c38f872d0e424a5c39885ad0e661bdc6b084750b3214d439486e320ca3b7439692970e661b8c39086f70e3e16643948ff9231e1cc41378733250a3bfc6b98cdb0e49463e391872b09e61814227918f1f313b767128f5d0e4a1c8c1da8edca3cf1cbc1ce91e70e493e6686491eaa0cb1ccc30a868f1ae54a5e94b87310e4a1c9c3948133076a329c1a19064a52f4a5c39187291ff21c9a931d2631b494a5e3928731252e1c9c0bb872902660ed47cc8ca6a52f1c943938729252e44f4989872ea52f4a5c52389ab0e5a1c7c39090050e521c9c39587310e4a4c4c3978133076a329c97690892116224c49988a9177a3b9c51e8a4f1bda3bb467e93051de246e477d916b14fe35bc607928b23ee37e45788b21160609bc8618c770e5a1c7c94b87250e4e1cc409991ab0e520ed465390c31aca082c1378bc90e5608048a087210d0a337c7e6931315e2224c45490051bda3bb467e93051de226ac8dc8efb22d629fc6b7872f25da42248458c0f148e24cc5de8ee724e62a0c5908b030cea3ddc7fe8a8f189d31de5588d0f1b1e31da89ec72d0e66181439286f70e4e1ca4370873102664bb4724854122aa1c9c38f87250e6204cc39483b5194e4c4c39091830c0a118c37b868504de326c861913d24c243bc7e6842d24de3fc42778fa2a1131ccc37b8d1321863bfa5dec7271ff21ca294bc729252e2ef439752978e5a4a5c39986f70e4e)) (q (ReplayFast.packedGroup 6 0x341c308872c9a0f4b148678d0706ee330c39783e51745341e978836b22423912753d0af03e23a9a948cbcb2521374e9098dd3219e1cb468386112589341e6e9824b21de1cc413d8d0725c648aa683d0ef2426433c125872d08c6341c8908ce1068240ac8044d07a1de1c24398827b25c648ac6708d712056341a6e9d0ef23f6016c07d83c10a7a484c688836722420df41c18dd30e121cc41848ce1068209ec8198343247e397489c8d2d25c648b40208dd517a6330c5eb8f569ba72f545e7912100b614f49098bc71986069c85781f703e2374c90d87230a1e143496d52138dee1cb2689c6f70e5949c693887269e7f1cac11b8f3ea5232f440d14f6b8e124b02819c3b5068a40ca67fc8a90e4225ac73d913519fe33be90f8ceea24b06048924cb592d6334465a8f6a9fa7383c48e4c758e4e1c249084f1380ae03047544fad80e60c2475451a59bd6479444a925b115530d661a9134a59b2f3c9664fb58e560c247c34e0d80b607f41f681a8a2d705c48b551fb9d1247ec39351d18672474263fce890e4e47ec39251fd9e2247f2923ca4714661ca47e18c0f1f3e4254581924722a22c448258c7ea3fb3c548fe8e0ca48f2c0c7cf909522a23c648da8cfb1c5a3c349238b131f7e3ed41c491a49e533a2439391fb0e4938368a88c7fa36a31fa6b4d1611e1a3ed46b48b151c1a33ea63fcf0d1c5a33ea641d1fd22a23c346b48c831c1a2c547da8c7f151e3ca2782c721091232ba7c9c6111f2534ae76a868125a149ee1bb927a9cd31cc41378e689a5b1ccc7248d2d1f27432c7c94e899d121c928ecd1d90e6134be09d813d00fe39746978f369cb71cc41cc83ad1cb543de87b8d2a9f47118c37b8fa2a30b1a048c24d77a48e2c0c7da4e899d121ccc6bb872b0e6214c4394826f19b63c143964d778e6204cc8fd8d7705020a0c9384d779aee3eb403f8731076a3a247c98f73057a3c4c3964d7780fe47ec397916d1aed3eb63968e891f5a31d433a8e890e6618447e987210dee4a447d68e890e6647ec03f87311fda3f4c39086f708c6344c14082832426337c86c90ed1f053eb6396872f23f61cc409983b51afa0a041418fad1d121ccc37b8e309ad733fc6b54d138e66184468991211ef931d6399861118e94b86454891d23ca4b846b54d9b9b364ab2789d1211a2536866d08f129c633a2439985310e6204cc8fd81f100b60fbc7d58e311b6e337c19e80e7232206bc64591629ad722a43908d6b263a3ec27e9c73123f604cc7e94d138e661bdc689516b82d231a28ecc3391cd1457652391f722b9387e11982daa5ff458478c8f1b19f63ba4959cf0d248e4acc7da4ef9948e45147e18c0f22ee421c78a8f1b19f63ba478691511df24252958d135256239ea97dd095252745447864ef99f3e3be454f8aa120ea2a543329292a34b311c8d24e7ba3c24c269848e7b233d4a5e7cf91c91c0a4a5a8aeca4722ba28cc7e1517d948e469c8be4c3592fe3dfa6bcca471af145f6519917ca60f28cc98351dd9466477294bca7f234543be87787290e6209bc94b83410e4a0ed47b950ef8e521cc413790ef252e30d4390871f0e4e16b497d872326321c92877d29721de1cc4394826f06821c7c61a87210e4a4c643918f7d25fd368632a8da0a5ff1c9c2d684750b363d7c97f8e24a1df1cc439283b50e564a5c1a0872904de3dcc3948731252e4c64391826f068230d4390871f0e4e16b423a859b1ebe38948aa85390a761cb486090ef1c82387c8d74e6d974a2ea473652e3972e4b8a7f7ceed1fde1c92694c72521a234a2923cb1b248d3c3658c9246a36b2c848da4f1b96423c6a6b4cb211ad1483e9078f0ca2ef45dc7864d6f9ade3c32784d20f1e1145768bb8f0899f333e48ae517da2fa4762983d17d15093a9685781f11d4944be897871e97fb2ff439652b9a5724c1a735ce6b0e6543b68768720a42348443934fb19f621c92806cb9b20193ade1df8eb6a57337b495c4efb9df645aa839d1b91de645aa61ac725252e30d43948731176e41cc38f8df702464bac09987230e4e1c2483f5073a0e61c9439883b50e524a5c1a08ca7186a462c09b8d0920ae099c8f850738e4a1cc41da8729252e0d0465381230e4630d45db907302661c9c38f92eb0b4614b4961917b0b4e1cb483f918b026e4a5c61a87290e622edc38387030e46323438f85a31a120d0465392eb244a0c14338826f0cda1cbc72d92311e8a305476d93010d021ca438f82331d3639f48678c590bee310491d85f91ede3f6437591eaa0e7224c776872512663fbc67e8731076a4a5c61a8729176e0d0438f896b20e6470c653918b024604cc09b92eb0e46247439389a91a1243a46638eb31dee41fc2cd84811de646e4920818b0466415c74d826d21660ff41fc897f0b5a3514523916b219e0d8c72d88ab1b262bc458883990746379c78391f71db249cc6f1928b0cda1cb494b8c350e521cc45db86810b5a22ac5478b211606224c74f8ecf132a47d444992f7150947d68e48a951e2247d478a8df1163245448fe90751c0a443453f8dae986b1c94547872d0e561cc439492971bee04cc39381230e4638e4523871f0b3626a448e813725d60ed48c58341164230d4558826f1eb2348472d872f15e245bc88a90db051628cc52d8fc7241a401c37090c9232e24cc679921709e630548224cf39606) (q (ReplayFast.packedGroup 6 0x19d485891530e461ca4137830b1eaa1cac7448727242212043908e3d05723e9c7f091191f6a1c941a08e5b23363d34955829123b63fda71ecf550e561ca433786751c7a39145d18dd522421cbc1ce823d1d3239a489b8bbf22bd3a267aa87290cde19d474490f71c8a2e8c890872f1cd244dc8924f558e4a1ca4137866f0cea3d548ec872f1b0e2e8a8ecd1d9073a1ccc68a8e449eab04cc39384890e42124424786751eaa04dc0978729061609bc33790b11ac21cb43978ba3223239041a08eb705fa3d3472d831d261a359c1fc91991962080c0fa8ca31fee47b4148903900a2066c84e922d1cc20924910503984060d0481c8b9f1f1642840c99222a07346b481c8e34a61b1b849864cf78e5629f47028cf69d0f1cbc7438e771a71454e8a987249c0304a40158e011fb93f8603983251fc1331666280a89caf03bc72b524580e60c2c9229254a2a7454c1378728a2a744fc3944d1b83e2371a86fc6050e59304e394872d0e62304c3918fbd0e49304e8778c13223e3f04392813321be06040c18d1b22a61c9486f81850e66344c0c181811a3645540998fc1223e43bc6098ce7231a1c243908cdb1c9237546c08fab1a3e0ed43924d1f9ee635f45f3872f1a3e459c8985153a2a601fc9688ed5219644b47408d811b76161464750cb830a1ccc8658d13030234347ca872a9b0343bc4a2807b1d02052c6b250df8e4a04cc7e0911f21de07c460990df0d02339c8c68d810e42118c66f8df70e4a25148778cf1250a414a6fbc7331a263042678d0ef18261c94099911f1f82437c0f88cf11bee1cca86fc13321de07c4609915321ee01fc86290df0e664b442be85850412344c8658ed51841463660987cf21ee1cca673d0ef1826339c7b587329827304c39250f9a1f22fc48c64f8797e23e1a609cc130e61347e3968d1f1b5944960f8872b224a457a888c6052221304e7de8723128a2fa460990ef0e5a3c8489092710302060c79b8f7ca4e3448403f81f10266437c0a68ca70e513c8687b873323f6344c395830900fe016c0f881331e420af47c986170c2a0a0c14092711f123eac29e8f5d0e422f1c86b8bb91d5d3fb63088732982743bc60990f70e6618143964c139f7a1c8c87b87331a26447c4a38945250e304c14182811f1244443904c1380fe43dc79091211ef9414e0c2813320a63afc0a6807b00ee304a69cc39d1a71449602d91249e431ccc6898e451e423fb267fd1fb12d622a46948f7f19fe467c7de92e0a37b341489a4d81a16216146c04dd18e5601641738e9299bf337c2d6905297733a4c5d88bb91ba142e64548d291efe434477791c30e42334468190b9237a22a46b54f259e4a1cc2869c72d08c6481c8698e4ca1ef1cc4792c7251e4a09bc3944f258266361a8edc0c523b646647924f218e66484c7904e479c8e1cca84cd1c320e5391e9098e46a02f1ccc37090172131389e39084631c4e354487b5311a6221c9285fd03706d54c468fd93110e6147ee8fd90eea62343bc1dd93110e1242fc39080430a7a016c65583e5219a3a5c1dd804300da01bc8568e171b6a2f149818722a19b43345e2848101f60d046fa8cc3215e07f40fa8fe907922f2c6484fe9868203ec1f283bb1fd241045e78bd507060df4650924b1b4e3f947fb8baf2359330e66190331f75433674b83e50e4607dc07490cd024647541e6926c9957016c9888709217e1c8429e921319562edc6ea8e3d0c221cb25e5cbcb17a2369a648cca91a9232447214bb78e122edc1dd80430a7a2eb45d48f4120622f0a5dbc72f1f2e1cb25e2c53d20622f0e5e18bc519223a92655d2130a7a4c44384866f17463914397912101da32ac39453118e621ca439690bf0e424c4429e921321de2edc13d832100e6466c8a490691f6644045d180e3224232aa988d0bf0e421cc4988807321dd42fe2d6853d21de42fc85781f703e21c8c7538d070b5a43bc85f873104f60f048a58b9b17420d0c72e8fa12301452e683853d0b5a43bc85f873104f64b8c8a58fd10e61452e397872d08c60c248a581f7215e374c07d83c1174a31e4909922b245a0d8467090a5193640ac6b890931daa382c60885831ca63ac469f816b1cda3f6c8ad8e729d4f3a9c90d84851f923d727e8c27b06623f4491550bf9a0e374c87791fb00b616b429e921320661cc413d92e3217e1cb4804921501da0fbc69d5009a42614f46e98d0721de47ec02d903320121cc413d92e3217e16b4396846321de1cc413d92e3261e1c8c18491fb00b603ec1e0928f0e6209ec9718ce1214a010479d8728a51f4a3c809922b025e39741259097056e42b41b58f691be60e2466192571baa1b2472850bf8e6209ec87791fb00b6071c0dc81a9217e37545e792532242338469652538782494c915530f8e623d1c852930ea01343bc8fd805b1ba640cc68385ad0a7a484c80490cb25220fbc5e3872f2242311434887311f3a439c77a91c70e5a4b9c6069274a52343bc8fd805b179a4a445e08d07061214f42d68dd3206640248659213224237647578bdf1eda40aa948cdd321de47ec02d8bcd03724a44661853d0b5a0f0481990091a0e03ec1b5824b0e5a48540eb8e7301c63db48155033878a0f245e65009a1de47ec9098ba31c7a1cbc6ea80ed24b2068c39681d72429341e87791fb00b603ec1e085ad0a7a484c38484891d4e) (ReplayFast.packedGroup 6 0xae46e88e9305ca322416f90331d4a07f40fa92eb0e7a45e48b58ce3195140ce81992d6a53b1c9494e8f0f0e514a7687b90ef0e4a47ec7b58def1eaa454c3918727242640c494e8f5d20de346c396868125f24b743338f330c22392c8678c49240614f47b285a70b5e01cc1da83411862322c978904307920f1c62983c5259a016c7d686212075314e6f790f70e4e14f4877872523f63dac7aa91530e463d9439680730b5e169c81886112426480c3408c49253a199c97c8f5d20de30c42a589951606314c2ce8ee5151e247463a88ab19d626a44b590291dde4c148398da312fe3dfc49991e5256232d46078d6f1fc64b7444a8ee71af22a545d98af11e223c543958e0524c6320a830c6770e5228cc83090490bd23d3c88c830b1cb6329c7e18e411ebe0bf45788a5d1a3a3a8c8bb8d1b063a22546e4910522ca3b9c8919263260e2a545d98cd71e22411c67b805b218e3eb48d691da99ef2a3c3968cf71ad130c6391859d1eba314c9098c3118e2308c62f8c67221e49943598c6b186e4a6470592351fd61caa818c72523f625ac6f7897f22a6247487b87270a7a1c8c63a88ab19d63dfc8148eef260a43bc7b58f551eca24cc8f28cb5148e26a495891f720e640c403983b506822c0c39686810c223f8c54792131a7a116c23085510a9a265479a914f209231c43974f358cee3ccc79a8dd50e5a11848a9872321ee43bc0398f550e4a0ed41a0861123f63dac3938f331882199c7998dd521ee1c9c29e90ef0e4a47ec7b58f5522a61c8c7b285a70b5e40c463a8073076a1cb434086390c3a318c3958c5900b60ae46dd8e5f1d2635d45e18bf11a31310662090cf0ba23d7496e8d1b1d0e375402d82b90c563eb472f8e9317e240ca743c72b0dc23a1c3944f358dba4be479a868f18da143c93292dd1a363ff444a8f131dce44348be91a71b4a45dc9838a951766335c6498f151d1a3c3c3944e8d95e235a467b83e500b63a347d6912f193236ec71b8bc3202a0bac68c8c65046243aa97cd2f90e5d40ce68c90331a2132be3968721091232ba7c0ced50d0237fa704d2131c12434a746c0791d192e665cc8b9b05063e025e6cbcd177137be6f78724983f307c6c64def9bde1cb434090ef1fe61c247aa86111ec2454c391834107fe4424867853d1d2a3d926f7d0ef1bde1cac79791130e5248249184f2f8e5209bc79792cba1de2e5c5ce8079259d48c690683ff06821c84979d109219e4bf2743d1051d0d4aae399872b25563dd2744c72904de3a243998ff322a61c8c1a083b50e5a1a049798f4f24624b2c8c28e890e5209bc97992830e5235848588fbf0e6643dc4d49153123a40a48fd896b1dde3a241a08d6707fe25fc90f929b23721c8c394826f1fe63d7c95091351c722a3c519929f204a1cb4702915d15e229f46078f9f1606291c7e184ef18f20ff41fc90b32232357c8fe86010616454c3918a5b14ba41b46ed85fd051a07d402b900301523a2c039907f19661c8438187071a62481a8fed1a3152a47f26afc73306821ca41378f4ca5071ccc1a08d6707fe42cc7f9872d06161cac9418d5f235a45548cd8e1ea30b1ccc744872904de4bcc1a08d672166454c3918ff31ebe1cb487b8f550c02461478280731b9a1ccc74483411ace42cc7f9872d0c023c14394826f061601cc17e831d216229f476692f322a643dc5cf8ba11f16341473f91fb0e663fcc3968e05151e3a241a08d67216646145ff90b114fa454c3918e39148e28cc87b896b1d9a1ca41378f8b1a0a2e845cf86011e0a0c2c03982fd063a4a7c781917123364bcc1fe83f91ebe44647aa87871ac22bc4962909d1e9a396c1488c3b196207d47fb910b0152166c83f842121c640e498d8671193139fe73f8ce915e21ca4519929f0e6647ec1a08d67216646145ff87231c72291c7818e05151e45c44b586011e0a466c962909d07fa0fe41a091191e9a396c1488c3b196207d46628ff69b9b3cbc5ce8c6f1b9a014469e9245253a41bc60a867109d22f8a965c72b2556357a7a7cf4f23364b2a5f1d26518cd4b167028a8f0e660ffc859918517fe291c4d4891d20523bbc4bf929b237245148f18f9f0c02433c5818363258a2c444558ceb1efe44d47e191a3152a47f2979c7330682359c39783e11cfe0e7497991ad17c63b2270fd28d0e4142c63998ff30e5a180474483411ace0ffc8598729061609bc7aa83e500b6357c8aa818b031232bc8cd93012162387a950c7231f8224748148f7f12664a82858c2cb0ca642748678c40995f1c849468cae9d131ccc1778e409eab3d5474490b10a7a1ccc392872906723d62858d0b11eaa455475f87249d133d548aa8e891abe3a243998c7f12d643dc393848922a624742408895205e40a477788ab0e423f8c67c8e3312fe451c7d88d03135245646758ef3216a12447aa90790afe15d4578872f0cde19cc33587230e5629f4581872d151e46fc2e88e051d5a360c8b886511c261c9471c8c0f1f3e41dc58991fd152a35e44998edea0ef1a5434b90769d133d548aa90b10a7a3afc3924e339eaa4554719848920021c92719c7291eaa1c847198e8924221cb48aa826f06820ffc82e8e3d0d9e349c72087249c7b1cac39784911eaa19cc7569078a4234be4744cf550e4238cc29e87329eab3d5485992130e660d046b382ef05860b1479787249eab)))) (q (q (ReplayFast.packedGroup 6 0x2f765ee8e671c723fca733cbdd069a399c3914bdd869a2f746b390b304da3e0487b872717422e6c7a6828f1d124b3c8b78e411ed61c848aa817d251a46bc97785ad0b9e306c6354fa3a42635049468fa2a15316b490a51cf9c0a473a784c72d151e3c22894cd6f225242a2792ca7d1e494a5e3918e0f0e5d3c467888f149ab747ec3924ed7a12a3b5c6ad4ea39d464a5a784cf09241e38148a14d5b95e61cbc5818d5b1e29301e53f8a8f1add47be6f591ef23c93c6e8fd8724a36b1cac15b8f3ea51305e49444e2b88c61a14952849b1c553876396864f0de6480a944d2891b954a4e6cd8e92a5f7421c97d4f159e2a4a4a97dcf1525f54a4e9498e2ca5f74bec71650a1973a0ae41f2818921412f365e68eae9f4742343428fa29a5f07c46978e1c9c5b38b48da8f1a980b30146008c071daa3de2700c06f1c014216842871ea22344443965167a2ce43e43994f139e261c7a95cd2b90e49390672090eea52f4a5c3964ff39fe643ba64ec30b00b632725f3cceb19ea22ac8c18894990f321c397872517ce3d643944c87a1de0adc39582c32136321c3968be517ce31cc6f787250e623d3485d9115200e3f7c964912725964aa439483b50e4636f47d0911d176a438c656841f0b363c046258d630d3231ac9698d88976b1cb41618def0e4a321c8fd8bb5056e1cac84d873121763f7c5cf8ba117ce47143948c7b15e23e5c5588a8f14fa38145f28f7d135225ac96492a9123a40a4777872317c2401c6de911d232e3f3c8e1907322e2421c8dc92d1064a0ed47d08f4d07460c2c5238db516064b2c8938fe318e6225451991451df232847fb828d14b6478c7cf909525fe45448d08f1923463c6c7e18cfb22b23ba44558f0d1c12439c7a5907d192d3be65818d41162242fc77c88ab22b1471639891c524d9321e643872717ca2f9c7be87249f1b3e348784c8785861c8464382b70e56121439684871cd61cbc5f387251eb21ca2643c73105860adc3958be517ce37bc64350bfa17e0dba643c7210b5a3504396846324264bf493a86852326480c3928dbb0bd617b46438c1120b63154327925f076a43fc9798e71037a1c8c95e8d491b3e354c7a592872596440c61e872919023d6494c872ea5e74bcc3994bb5976a42dc39787251aaa1ca285bcbb5058642dc15b872b17c22f9c7b582ed1bde43bc3988073202e3a7439450178e5a1c8423187270b5a350439892c91b6a484c39187251e9a497c1da90170e4210b493a5017a22a0dac80b835124ea1a1480392031e7210ac6088fe709de445a8c1c7270b5a460c7ae925aa16f01fc8774bb585da2ed48778f6d0e621c9491683b5216d38b67748cfa9d3b338417683a71d3a1c926f7c2c7256d431676a866905e94066393901921894b66499872523f64b6264fc9330e4a47ec4b58c9e9e533ca48774ee99dd237bc7164e419bde3902704ce090e65437e86f8732a6234c443994e899bde3a22888d1110e654c369868732a427484c39951a5a34a1cca7c9cf930e653e8e7d18732a36b37bc8da4bfd97fa1cca7e4cfc90e65485690a8732a2d345a439953019bde4c0297ed2fd0e65460e8c18732a4fb49f439951e99bde47a2803d0070e65417e82f8732a43b4874399525ba4b61cca8b3d1670e6542866f790a09d6737bc7594d9f9b3e1cca7a5cf4b0e65359e6f78d66990f321c3994d4b9a961cca6a9cd530e653ad630a8732998333043994f758c2e1cca955c5470e6536d63488732a5971c0439951d18e0a1cca98cc7c30e6539063998e4126321c92720cf2912d624748148eef0e6609bc18590f713521c9c72091d10e5e2bc43928e8915624b2c90482f305f61c8445490ad00fa3b546758db52556470c8398f751d6a46e453e90b30e5a2a3c7029171210e118c977924724d6413c6938c34a3a347443994e418e6609bc72087249b7b1a146de8d2a9e4b468c8d0d1a10e593dae85680930e4d307e3908457183e15726f7cdef0e6146865478e05234137be6f78f6b1e4a32bc87e92cb0e5143f639290fd21de04bc7b587211e4a4b0439592a71e6e37bc2d68137241a14f490987291a4642b4879c72121e61cb287ec725076a0d046538728a58343bc02d92c107ca37bc792853d1ed61c8490990fd23a63c946f78f6b195d474e8e98309057209ec39690ad1d2637fc946868524ea4bbc2f78d9a995f14f4909872d0c2232ba87ed0fd1ed61c846f78f250b5a14f490990f70e5a118c342927520b610b43668d351c41306e39084571836157287ec72523f6016c96083e51ed61c846f78f250b5a14f4856848921fa43ec1408f6306820ed418482b91f6a0f647498f8705ee1cb41fe903717f235fc90a832d1e86373c6b68ccb199a46547c252c19ed61c846f78f250b5a14f4909920d0e5a32bc23182b90d0a416c8568d0b0e513c9679287269ed743bc7b58725258242443958e3922a61c8a7c3cf871d2542468488f6b8e5243bc7b5872500e6466c8c592ce9ed71c941da834116061cb4340861121ee43bc8fd8f6b1fc62a3c6f787270a7a26a4523896b242625fc7aa915300e63adc391891d18ea40a44558eef126633ac8f293051efe32d4958907323ee40c472590cf20c21cb43088681242640c472590cf240643dc393853d21de1c948fd8f6b1eaa3adc03983b506823ccc94e8c6f20b23d4430f872b07ca) (q (ReplayFast.packedGroup 6 0x1cb47e990bb0e4201fc7c68fed2426350493e86851f9243cc2c2848721ce30a46a650bb8e6243bc85d8fd30e4a3e241408eeb1fa542ee85d872921de3f4c09e807120a202cc0588d65196e4b426b2d0ef1fa601c46b250bb8e5a1c9485d90ef007a3f4c1048b9700e23fb49098cb9076a174484f82831ee532e67f692131971455687791551a82406265cd2fd19712e768778b9d1742060480c50bb8e5242ec7e987310e56403439290ef23363e2285dc731196e42ec3924fed9fda437c3954fed8e6243bc7e9807f256e3fb468587289fdb3fb439652a98e4e1cc413d87231a82484c84d92a9243a39227e9c7291fa61c8c392913f0e6209bc3944fd39fa622ac4bf872523f625ac7508f7f126634a2750d0ef0e4a26a47509135132a264c0e98de90e4e1cc48ef872b196e3f4c39080731a82484c7d7909b0e5209bc82f92d12312392419291211b863d327d7cea10e4a47ec4b589a9226a3ebc807910d26123f4c455872f12664794707891c9d43477c3958ea10e5e426c3938d41242633f46ad8cc11c924aa43924d5b8e6209bc3944cfda1de26a47e988ab21a224746758cfd1d42477c6ad896b1de64c148dc90b50e561cbc84d87271a82484c578873114fa32dc3908073156233047248b030e520c2c9688c0f200e473c6029129212a421c8a8904b1c5a3c3458990350182015c6e0872520ee4bac9764ea18e4a31ec39451df8e621ca43938cb71fa61c84392911ba1de0ed4137919b2236477a6cbd0ef0e5a365c75092b71b8939768778b9b17420a0472e4f23885a3c8a7e9d0ef0e4e32dc7e98731251a1c9439492090e6209bc3945209a41240348cd92e31a2e3432946d0ef0e4e3504909872d251a2a3c8468a7f24f23f4c64a88950e6226a44bf87251266327c8fd8fef19fe25ac85c8ef3216a35bc87787250e4e3f4c3988cb704f64b8c85e87289adf303c6b78f6704de1ca27b3d0ef0e5a1a147e48a4712fe1c9c6a09213251a47ec4b58895217226a467f83b5151e29fc65b8ab125c63d9c8778cb725c60ed439684631a82484c946927d0b5a33848528f93026e36a462490f3183a326c2c1857921ce30946354f679ece35ec9708137245a04bc8d391dd1af2321c72e9095152a3cfc8568c9315e24bbc70d8e22a17b43bc13d90bd2456489c852508d8e5a43bc84684630e4e3504909928d24fa3f4c18485ad1f924444901842b0c52189c02d8f391ae63d7461490e71e46389403990af1c5549e693c87289ddb0fbc5e392370e5d49e693c90ef1352325444a8eed1e3625ac77787270e623f4c7359305237225fc7bf8ef300b6367c2428487215a0c246a09213215e48e46e09011176231f49868ba3246e4adc5e38e471d26459c5dd917f146631a489a90252622366293cc7270e62367c2438d4124361c94975850d24f21cbc973872c98fb43bc3978c7d07de0cc41ce80e71cea2eec64e4d99a1de291c8fb805b196e0c245588d4124264c345d19237256e2f1c6cc8eaf1d262bc48358bbb1466448c7e18b031e1139ae4998fee9fa71c9487787270e621cac7e98e6b23f6350490985ad196e1cb480391af24fa42a49468463259242343428fa3219e0ed46458c2919a6387489090f3085642fc82184fb00e64a945fd8cd9187e15bc0e9872904de4b448c48f4d064a370a735c487090a39ac3964fd38e5e29f43958c95112a3bb43938731196e2ac44d4921312fe1cb45478e051e5246bc4b585cf1dde3f4c84c93051efe45c48dc8ed7239e1ca46078bab23793f4e3928fd319e9325639385ad24b6143428785ad1a82484c3968685251a118c64a8bfc996f32dc3924f09951e3c2475192faa01743bc395823b06ea402c5f6836a996f1ca465b872f1f2e1cb265bc73106623d6282ad0ef073a1cac82a8cb721dd2eae5d58ba70e5e08e46dc51dda3ba303c8e44fa39d123e8a854ce892151460e744918297cf3a245f350df9d12437a988ce892621391e7448e46a2233a2488851679d12459a986ce892619484e7449212a34b3a248d24f939d123e4a832ce8920c92e8e7448ba2a5933a249644bfd9d122ff27e4ce891f9148567449214a2d33a248b44e6b9d1239aa97ece8925f94b9e74492e69a9b3a246a652af9d124aba93ece8924f93e5e7448f96a00f3a248034d739d1235ca82fce8920bd4876744921ca4b73a2492d52b79d124ada6cfce891b3d48de74492369a973a246a54eb59d123ad27f6ce891fd933067448cc09eeb3a247ba4d419d123502955ce8925554236744908c9b6b3a246da509b9d12426a724ce891c914b2e74492caa3a33a248e853199d124c625edc72b14fa2f6c8e74f259e4a1caa8b0d1611e324acc7164e239c46412c6bb8e2c9d133a243984de196222c4c8918de1070e0e240fa80d92109473e8e7872c9e471c848739274a5c325fc4b592e11e4543de44a8fee9d133a2487b872a9d131c948778e890e5a33bc89d812f0e5209bc5ee8c5c99df1c941da8341194e1ca2744ce8921dd3c8e45487211e4633bc77350f7a1de43dc7448724a1ef0ae48778309173243dc8b78281260143de39082b921de2e6418490f70e4e0f9402d90a11d6642cc95a91e90e5a45540c58f630b5a3b1c231928d254649747b592ef183e31ac93585cf25252f765ee834d04da2e845cd830b1d1234848b78e9b1ace1c8486790b3235d) (ReplayFast.packedGroup 6 0x3832901d2031b2e4adc2e783b517323fec082924317ee42940e18eca982743bc65b90011f82447c6098d41242646ec395805b0612367c7e987250e561cc48da8ed31b7e40047e987310e4a3b4c39583ef182635042d692ab1f923d7490d87289b7f1c846df927718c9367e3978ba3256e0bdc6cf8cb720023f4c877872b06121cc48dd8ba3256e0bdc4a389450e4a05bc83d8c1317d233246a0921300b636fc93383250e5a4abc75a8f5d020a0ed493b90a5248634646348ffb1d720b9c17185cf1b2e1cf42a981fd20ce3aa26cfc7210b5a367c95584871dda3a4c7578bf10e5a3fec2e78d9aa3df47bc85e8e39217629fc708872d1baa3f3c73d91a7193e470c84c91b9181e47746038ed71c7242ec53f91a723ba425464987251e8e2bc43948fd320aa1cc27a3cf471c7242ec53f91a723ba42546bc90bb1c462a3c54a9083153e2a8483a8663206a2c0c78a51efa3de3f4c398872b21ea247c6f58fd30e621cac96f901d1a014b7e396900121de3f4c79485ad0e621c9409181f723761cac02d830908c64b7c0a0813f1a4a3fd26f5c721203a34028f7d0011fa643bc48e87231a821cc439289331ec247bc8f28deb115622a444a85ad041e45a492d872d1f9214342878f5d1a963b1469b8495254943d67e987310e5624cc8f288a9203a34027e7cfd31e5243bc398872b126634a47e788a9123a43d40728d009bab2c0c65b90010e5a1cac6ea8d41242646ec3988e5d0e4a2f1c6378f75245a39249768728978f2f1c8008cb70e621cac1f7872f1baa484c8dd92370e4a343c39452378e42121c91b8d73256e342c3944bc7978e400485e8e392176419464f893323a24b2c39583ef15e21cbc3968e1114fe1c8445485ad1a52464c8e190991cf63f2c8dc91a7181e47747884bc78e4a343c3945065996e3f4c8008f29217a3d1c71c90bb21de1cb45478dd524261cac1f7872f20ca2bc41f68e111a8246ec184873114fe4abc5e38ba3246e36d495b8c6d05ee3c8c7f1901f24ce34bc77a88ab21a23bbc872847f112a37b495c91c32132469c6bc91b923ba2a546079095180e324c8b087291e2a420c83a8de0a1cb32dc8778fd3217a38e480090bb0e623754909872d0e560fbc3979065255e35045e392371b6a0c248dd8ba3256e0bdc7918c6d1a5e3bd445590d11dde499c80f8af107da0fa4708805b14fe1c944998105076a34a487291c3213239ec39191b9181e469c7ae8d9d180e47746e38bb1210e425478991229deb40047e98d41016e3bd497592509e47400479187209c231cb47088ce10e52343c3924ce18e421a1485e8ce1123a2c0c4548ceb1cf6345c65f90bd1c7242ec87790010e4216b4398891d115236448fb90291dde33ac84c846323761cac02d83091dc643bc85e88a90136025c44a88bf12663b82771c72914663b8c7e18af10e4a3cec6dd8d511c523a1426784d501ae3ff48998f08997f32fc3944d17a1de400439084630b5a46ec395805b06124b7c68b802d0e51384670890011e5243bc7e9872b0e5e395c48e872307de46d48dd83090e621c8445485ad06621c944998105076a402c92c8fa5204e225486091691b7633547c882bb1d95384639787251fa61cc43958dbf236a49dc70852599fa63ca487780ed24b249ea687ccb70e62446c3954d178e5232fe3928cb70e6209bc8dd872b197e397468b8d0e99c343bc80091bb0e56016c18481f719c243bc7e98731203a1cac0fb805b1b7e3cda670c7210b5a118c96f90ef00661ca28ddc72521de46ec39883b519c24bac6538728a377400487780730e4216b48778fd300fa01e4398872523761cbc8da8e10a37743bc398872500f246ec9168f6d1bf21ca28ddccb721de4004039873123764c647b587210e560a0415b8dff1daa1cb4670927525de10b439490ef24261cac15b83090466431c74890cf25fa366c7448e630e6546ee80090ef23763504800521ba00243bc7e98f2924b61cac02d830b2376486c6d590af005a4a246868bcca2bb3d1c71c90bb14fa2a3c8ae8fc3210e2f6c8e790951f7e388c6238f24974740049098d41174536466c88fd321de42f48688eef19d6470c8dc8cd11352304c7b090dd23c13c4684a8c071e2134068778fd303ee016c6df8f3699ab0ed49168cd51fa540068778fd30e4e05dc39290010e6136466c88fd2a17b3ca44b54e39948e3d1e7a38724a36b46d48775123a2463c527a3ccb71fa643bc7a387311ec21c9c3918e390e5609ec97190bd0e513d1e8778fd31e8e1cac68087311ec238e49548fd31a023d1c3958e39252d3d1e39890ef196e09ec7a392e30776429481e52aba5562fca894cc0f2251473e6079129a17644a48e792fa9caf43bc72b8fd29e6f32dc87780731cba0c2479b8c651c0235c285dcab1196f1cc48778fd3196e1c9c7b087249fa71cc48778fd321761c8403f8f8d24261cb4231927d172e2e6c8aa8c2f242a0a0c7f6872521de30047e9927d172e2e6c8aa872d21761c8403f8f8d2426118c617828321361cac18490d50856389a7f6cfed061243bc39690bb0e423f4c03f8f8d172e2e6c8aa921308c630bc888872a9fdb42ec390872d08c63fb490990d321aa353a84dcb97173645541418fd3027a426c3978fd3027a0a0c1da8d7ca1373fb4909909b1b0a392293ecfd324fa1c948778b9d00fe45b4924527da1de))) (q (ReplayFast.packedGroup 3 0x1cc82f90d11dde3bc45d19157218a24cc391891d1a5247946c891c32236381473d90071ea52e8e7ac91ef20be2e8a702d1ef1eb21cb45818e051df629f48ae8c43225131ee3928c7b0e51460e85e91ef2386460c87b5129a3de3bec894511fa3de447c7e091109eb31cc439787250e520cc47ac51efa1de3f4c39891ef13523d8439251efa3de304c7de8724982740048f7872318264b2c8e88cb721de3f4c8dd87310e563974392921300b60c243969203128e2514292852b1f82447c6ab91b71b41480e9018fd321de3ca44a389450e4a05bc83d87310e56118c22d8721221a072475c82dd05c649dc80f873d1b96) (q (ReplayFast.packedGroup 2 0x417c394826f24261cb48d78fd32592433c97192ed218e48b27e9d0ef1fa63d6480091ef217a417c2d692130e5209bc8ab891d0e464b6464f893314663d844d48c7b15e21cb47e4911f2592460c5f383b5257e46e48d28e7b1c09417e7e990ef196e42f48f7872904de0c2c5198f61135231ec57887211156) (ReplayFast.packedGroup 0 0x39887251eb240048f790ef22424b2439650efa3de40048778cb71eb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000009000008040000000000004000080084000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000009000008040000000000004000080084000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000009000008040000000000004000080084000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 91, 103, 122, 174, 183, 204, 207, 230, 234] 0x44000009000008040000000000004000080084000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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

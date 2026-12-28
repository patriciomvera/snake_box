import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf15db256)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13a844)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10a60d418)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13de74282)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xff5f725e)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x13365f27c)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14968b288)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf95eb25a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c8c8)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3545a895)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdd5b324a)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x143856)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x131832)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xced96242)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x13866927e)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11be3026e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe9dcc252)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14785e)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 12 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf55e3258)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13b846)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023e440879)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613266)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12581a)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14167b284)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xcad8e240)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f8ce)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x117e2826c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xe6dc6250)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14ce92522)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 34 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfc5f13e0)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12f65727a)) (leaf 0x1111e9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee39c5b8a7)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c436)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe05b924c)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x146685286)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x132834)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11fe38270)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xeddd4254)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290)) (leaf 0x1fe3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 51 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x125643484)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x20238440861)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1338b6)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd85a9248)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13f677282)) (leaf 0x2023c4778b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1005f93f0)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x120810)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13466127c)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1368bc)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1288a0)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1458da)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfb5ef25c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e80c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d653278)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da394568a5)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a432)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdf5b724c)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x145683286)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105e04406)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xd0d9a244)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x139e6c280)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11de34270)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12a824)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)) (leaf 0x1fa3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5a034)) (.fork (leaf 0x1422744d88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf75e725a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbdd742e6)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12964b276)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10e615266)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1035ff260)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x121892)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13766727e)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1378be)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc838e)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1468dc)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 38 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12f8ae)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63ac5d8ab)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x113e2043e)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12789e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x11018f) (leaf 0x148689288)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xba15426845)) (.fork (leaf 0x1622a452889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13be704de)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb4d62234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x121e3c272)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12b826)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x15a6ad292)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x124e42274)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xea1cc2a853)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e41a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x124898)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x15623445883) (leaf 0x13e675282)) (leaf 0x1121ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x133e6027c)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba354668c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe45c124e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x14224446889) (leaf 0x149e8c288)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12e8ac)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c651278)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c5d89b)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110619430)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12689c)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82286)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105603262)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122814)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x140850)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x138840)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x15369f28e)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12d82a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xbcd722e2)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x128649276)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b45588b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10de14266)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe260)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcbd9031e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x136e6627e)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x118e2a26c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xe75c738c)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x13625449883) (leaf 0x14d693524)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfcdf23e2)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13065927a)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac568ab)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11361f26a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xe0dba24c)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x144858)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722a453889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x108e0a264)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x123896)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11a804)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1398c2)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee5d53a8)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x149862)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x126645274)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10ce12266)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd95ab248)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1428d4)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1308b0)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x134e6227c)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11762726c)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14c691520)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfbdf025c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13d84a)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b434)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdfdb824c)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc53827) (leaf 0x154878))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x106e06262)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd1d9c244)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11ee36270)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xecdd2254)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x6604c)) (.fork (leaf 0x1ba2744d81d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf85e925a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x11d88a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a64d276)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x134838)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xea15422815) (leaf 0x103e00260)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xcdd94242)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x137e6827e)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11ae2e26e)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1298a2)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12222408809)) (.fork (leaf 0x1822844e891) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfedf625e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13e8cc)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x148e8a288)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c416)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd5da4246)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1418d2)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb5d64234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xf05d9256)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x15b6af292)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ae0e264)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x124818)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13de744e6)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19222424809)) (.fork (leaf 0x1822844e821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xff5f73ec)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13365f4bc)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14968b514)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x72064)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12e82c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc05792f0)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12be50278)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee35c5b897)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x110619268)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12681c)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1318b2)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcf597242)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1386694d0)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac738e3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11c63126e)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1478de)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf5de4258)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10d613424)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdb5af24a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcb58f240)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13666527e)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11862926c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe6dc638a)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14d69328a)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfcdf225c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x12fe5827a)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1358ba)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe05b9370)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x146685508)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1328b4)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x123816)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13b66f280)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb355f2bc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x139842)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xee5d5254)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x157ea8290)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb956b236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x125e44274)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10c611266)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd8daa248)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142854)) (leaf 0x2023c4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x130830)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x120890)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1346614c0)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c6b8c7)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x116e2626c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14c69128a)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 33 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef3dc)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12de54278)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3945a8a5)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11161b268)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdf5b736c)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x145683504)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x106605262)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd159b244)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13a66d280)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11e635270)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12a8a4)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5b036)) (.fork (leaf 0x13a26c4681d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf7de825a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x11d80a)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x129e4c276)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10e615428)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d452825) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1035ff3fc)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xcd593242)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1376674cc)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11a62d26e)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x129822)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14fe9828c)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfe5f525e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13e84c)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1722dc5a8b3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11462126a)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x11318f) (leaf 0x148689510)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x109e0c264)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd55a3246)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x141852)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb5563234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12263d272)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12b8a6)) (leaf 0x1ba3346588d)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15aeae292)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(bitC h 6 1 3 (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb8569236)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x125643274)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x133836)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd7da8248)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x19623445883) (leaf 0x13ee76282)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c62cc51883) (leaf 0x150870))) (.fork (.fork (leaf 0xe615429843) (leaf 0xffdf83ee)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x133e604be)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da394668c5)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x128820)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x16224446889) (leaf 0x149e8c516)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x79072)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfadee25c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc157b2f4)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12ce52278)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2d4568a5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x110e1a268)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdedb624c)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x144e82502)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x105e04262)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x122894)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63cc758e3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xeb5cf252)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12d8aa)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xbd5732e4)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10de14426)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdbdb035e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x102dfe3fa)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x121812)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x136e664ca)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13783e)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe7dc8250)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14685c)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e899) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12f82e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc4d82302)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac578ab)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2026a)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe0dba372)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1448d8)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10960b264)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd45a1246)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13be70280)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb4561234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x12163b272)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeedd63aa)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1498e2)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf4de2258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xba56d236)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x126e46274)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10ce12422)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd9dac248)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x140e7a284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x134e624c2)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11762744c)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf03de)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13d8ca)) (leaf 0x3d03e0780e91cc32054068)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c268)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdfdb836e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x10f18d) (leaf 0x145e84506)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x107607262)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd259d338)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb255d2b8)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xed5d3254)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x156ea6290)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6704e)) (.fork (leaf 0x1422744a88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf8dea25a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbf57723a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c848)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3544e895)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1348b8)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x103e003fe)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xce595242)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x137e684ce)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728e3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11b62f26e)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe95cb252)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfedf63ea)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe2dbe37a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x14224447889) (leaf 0x148e8a512)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xd5da4346)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13d673282)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb6565234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf0dda256)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14a864)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a621788129ccf0aa4732c3370639398e36086c31065398619d87df103539663338e589cbf1a9434f88329cbb092c1268d949cb735f43258e598cd6366a72bc433102539560f48d949ca7206c19b807702bd394619b83390a81393e40d8827063a332c0af4e4d815602b46cc4e4b8f8e1edc1924e498c3a18846cb4e478512204a6bec8210c8e35f43254e45865e149a721c243047e3652720c06b012138fe0f58dfc9c7b09241238d949c7708ac1188d989c73323464e4def9bde2bfa71bcdef15f938d66f78afa9c6737bc57c4e319bde2bda6e8cdd1142538be6e88a109c5b37445074e2b9ba22832714cdd1141537266e48a049c4f37245014e259b922802711cdc913fd38866e489fc9b7736ec4f34e1f9b76279270ecdbb13c5386e6dd89e09c3336ec4ef4e179bae275a6e3cdc7131938566e3898a9c27371c4c44e119b8e261a6e9cdd312d937366e6895c9c1f37344ad4dcf9b9e253a6e1cdcf129936fe49f8dbf1b8624c2706cdbf1259382e40883b69c1320441da4e0790220eca702c80d0759380e40781ce9c03203c03d4dff8b92208a6fec28104dd37ee409803b012137e623084d49bef136422984b29beb208c2e0871d0df937ce6cf83e50c520f726f8cb110ba62c4a6f7caf31b462bd26f6c5490a9615342a78d9b0c2a185c4194deb824e205a6f4c81b035606bc40b8de788d614f26f2c77d102e013440f4de380d601926f0c6e70dd2365a6efc7f70e99377640a84b3112e12c26edc96512ce36e61f788189b77276c6d089dc9b9327e44fd8dc59b8a11b4237881b01b220926e2c81701aa035c40d8471104937064f4885913d536f650a8a171b9703e40828815091e205a6e8ca071b5228226ecc9c9138e268c42b89a49baf375c4dc89c49baf375c6ec8dc7131e37544c08dd112e237344b18dcb1b7a37046e28dc91b7636e464d8c9911e536e66dc89009b7736ec4874dc99b9224626e2cdc5124d37066e089369b7b36f44a34dcb9b9625526ecc9911341375e6e38dd51ba626d44db89a3134a26444ce898d12fe25b44b2885312cd36fe6df891b1b3a24726dfcdbf123d371e4c18da7130937566e98dd112dd374e6e98dd51b8e370c6df8941128624ec49789311256247c68a891c9bab373c4a84dd39b9a257a6e8cdd11b9e372c4a94dd19b9a25826e7c9491b4a252a6e6c9571b3e25626e5cdbd1b8e25126decdc11b7a24d26e0cdc51b8224926e2cdc91b8a245a6e4cdc91b96326464b88f09b9736e447f4dc99b7624326e3cdbd1b8624ca6decdc11b7a248a6e0cdc51b8224526e2cdc51b8e325c64a88ee9b8f36e447e4dc59b76242a6e1cdbd1b7e24826decdc11b7a244a6e0cdc11b86325464988ec9b8736e447d4dc19b7624226dfcdbd122236fc6e08c91191e23a26e0cdb911ed36fe6dd89049b7b36f46df8c93192223aa6dfcdb911f136f64838dbb901e240a6dcc80b11e936de0048895001536d60048893001536ce0048891001536c6004888f001536be0048889001536b60048877001536ae0028843000d36a60028841000d369e002883f000d3696002883d000d368e000883b0005368600088390005367e00088370005367600088350005366e408880d105d3666407880b1059365e406881110553656405880f1051364e403800a9b2320140054d8f8fca002a6c6c7e30015362e3c5800a9b131e240054d878d8a002a6c2c5e3000d360e2f080069b03177c0034d7f8bba001a6bec5db000d35ee2ec80069af3175c0034d778baa001a6bac5b3000535ce2d880029ae316bc0014d6f8b5a000a6b6c5ab000535ae2d4800a9ad3169c0054d678b4a002a6b2c483000d358e24080069ac311fc0034d5f88fa001a6aec47b000d356e23c80069ab311dc0034d5788ea001a6aac473000d354e22380029aa3101c0034d4f880a001a6a6c403000d352e20080069a930ffc0034d4787fa001a6a2c3fb000d350e1ed80029a830f640014d3f87ae000a69ec3d5000534ee1e980029a730f3c0034d37879a001a69ac3cb000d34ce1e480069a630f1c0034d2f878a001a696c3c3000d34ae1e080069a530efc0034d27877a001a692c3910005348e1c780029a430e340014d1f8716000a68ec3890005346e1c380029a330e140014d178706000a68ac3810005344e003837f00093446003837d0009343e003837b0009343600383790009342e00383770009342600383750009341e00183730001341600183710001340e001836f00013406001836d000133fe001836b000133f60018369000133ee1b2800899f30d1c0044cf7868a002267ac343001133ce1a0800899e3076c0024cef83b20012676c1d7000933ae0ea800499d3074c0024ce7836e0002672c1b50011338e072800499c3038c0024cdf81c2001266ec0df0009336e06e800499b3036c0024cd7817e000266ac0bd0001334e042800499a3020c0024ccf81020012666c07f0009332e0318000999301840004cc780be0002662c05b0009330e02c80049983015c0024cbf80aa001265ec053000932ee02880049973009c0004cb7804a000265ac023000132ce0028021000d32c6002801f000d32be002801d000d32b6002801b000d32ae0028019000d32a600080170005329e00080150005329600080130005328e000801100053286000800f0005327e000800d0005) (ReplayFast.packedGroup 6 0x374c6304ddb9bb625a27b9cf7312ed3f7e3bb87549fbb20842e286b70c8d3f6e40c83eb1fad3f66303881c9faf20642a6852a9fa730f461f8fd3061620927eac82105120a3440e85c50c9d3f4e61e877f187d3f465b2823316cd3f3e54e8551153d3f365da866d176d3f2e721828504e93f2627481491b363f1e6d58d989f8b2b640d78ad69f872aac5568a9d153e2a444398a889f8314ec40d4fbf841a20727dec09110253eee182881e9f73034c1624dfb903a0844423820c9c8f391c6fd4fb786ae06327dac12f102d3ece0d78599102e0c240268dea9f630344067881b0b32205a7d7c7b10f5a20ca7d6c27310fa09b27a2c81f03c20a7c7a24fab8cd219944194fa98c3e188c732ce65104d3e9e4098099108e02527d2c30301da0b9a7d1c5ef1f430e743024f9f892612646cb4f9d8326060a7cdc19303063e660ac81571b293e5e40b846b1e2d3e5640e8d2f1a6e180a7c9c2650cda20827c8c223103d3e3e25284a71b2d36fe16088249baf36741c94e17894212746cb4e15903214bc455852a9b8f11442934dbb9036118c2a5853e9b9318a43128d969ba31d8c36a8f4a9b832d9411e8b669f173e2c6e08dd11b92387c4fb8dbb1b8e264470a89991c2e37644d64dc79c2e37646e389b11386375c4ec4dc19b7a28827c5ca3514663e2c5118dc114493e2e70f89f31c4e38bc6e7cdbd143d387e70f8dcf1b9a270c7c58dc71365373e4ea8dcd137227026e6cf8b135e26447c6ce1313293e2e7098e151335384e7098f8b1f1a37346e78f891b7d3e366ed896a9f173dcc4bc4f8992723c4c49d4f8795ca36b45734f85963e36ac5904f83903e2cb40fc8b2e9f032f841518be29eff3dfc4118c350ee630ca7bfc81d1efe208c619877518693dfe40a8c3305ee30d26e9c82318be3cf462e4f7d98fa36d463f4dd5990a36dc6434dc79c2a267c6e38f731baa25f270ace151efa376c6e94f7d9ee625ea6edc9651032259c6ed8e85102537c640f8b13162237c40e688249ef7057c40d4f7990321ed47bbc4590a4d3dd640b8139008239c27b9c9731d1a25d27b8c9c713923dbe220843b1b353db61cc842a9ed720742f686ab0736181266dc817024e336c0954f699b36369c6cc4f67904e1ed427e87a69ecb0e7c25a4f638d661abc4194f499e921e3c1934f619b06366a7afc52d10313d7622c852c9eb71d943a94f598ec61d4a7abcc190596306a7aac8230dfa232437f4f538c8a20827a8c52510313d3e40b8f171aaa13427a6c8270f3e23543d34f4b8e9e22dc3ab4f499e7a208a7a3c323104d3d1640f8e3b1b32010c74a4f43904e1f4436d879e9e831b443698d969e7f12bc40a4f3d8f8a206279dc29f04e13ce617482ed10613cde21888129e6b052c084835b034e0602799c0d102bd3cc615b82b51b293cbe17582ef106133de30986191b3533e66d58cf919ee0772796c8210c9623243264f2b9c76082a794c183031a21d42bc4f278c8e2082792c6f910453c8e2be88189e4310f421f88329e3f1c7c38d87190e3a366c21b843910653c7660c872118353c6e34086851b353c663b185e90e9d3c5e26788169e2b06ac0748e749e27013c40f4f11888611144194f0f89e613c44194f0d902e207c77083031d8e08740938ceb19b6366274bc63d1d2d3c2e2f38d969dff19e433a8d9a9d9317a4373874e996b216c0964cbf997e32d47648eff014d3c2636f86dd1b2d3c1e2f486049e0b088440f4f0394a2299a780c5bf1b353bfe14f881e9dfb193c4104efb8cc6228c3304ef98b9e365a77bc8171d5621747384ef58ce620ca779cc471b623122778c86d03053bbe0d28eb09ddb366c2df864e9d2321540514cb98f46230c3d44cc184e2220c1364ec99d9232fc65a80a310aa3a347648cc1195e32ac65c8cb51946327c7484eeb97122e72700cbeb1b5e2fb276ecc691db93a467488e009dd306ac0514ee785520c72772c88506493b8e2a2881a9d233a4403e831103a13b8640f830304413b7e318863904d93b067608c729dbb3b046384edb890e119c7414ed98e22209276bc81b02b63b5c40c4ed5902a160c76a4ed78a96151276ac4971da13b4e2e388229da320542578d5b09593b3e24b87f90ea93af675e881a9d9b11546cd4ecb8a021122764c29f103d3aee3ed8eba9d8f205c1818e709d8b1d4c47387509d87136c26f88329d8331b46d98c6e9d7f221c13a4ebd8fa63aee235853a9d5b18dc7564eb98a2a144c6cb4eb7892e1d5275ac40d08553ace6a18d969d63053c0c04e9d8d563a72757c48d0eb13ab631a8d969d5704c440b4ea98b122062701cd4d1aba366a748ce911d2a380c753c5d310493a9635f86ab04e13a8e6a78d9a9d43205425688b309553a7e3e487cf10653a7635a86bf104209041374e9b9a9e36146cd4e998b8a1ecc37c4e5b9cb6208274bc63b1b2d3a5640f8e9110f60882749c35706c2209c36d87549d23089440f4e8f853e207a746c07907f2206a745c8150b06125c744c815074a1dac2564e8783ca077c6ca4e8580de0fc44104e5583de39526bbc6591aee197a741cda10a1211342244e8181a60af273fc8270a1239f63db87a09cf713ac2788e589cf336842268493089139de2e786589ceb062c43881849ce71984465865e9ce304ac40b4e6f904e1e9c46d87a29cdb1b8c3728d969cd70d540ab81090301)) (q (ReplayFast.packedGroup 6 0x434686890d5174d434686890d3172543466f890d1170537c66f88fc516d937c67c18df116ad3e0e7c18e331c5a38c45844f839f062d0a719d0cd1c66433c56750cda196433455c50cba192432c55250c99f1243245474f899f12431c53c4f899c323e245344e199c4238645294e219b7a388451f4de39b3e329471e8de29b7b38a46de8a2aa213328464f8d9d00923a1c0144dd39b3e01ac0a680649f93139c0a38fc89d97126c3668da108ce11447654f7d8f0e0eea7bfc7e10e61384e40083b89c3f387c7094f739c3e26f47b98f7f139d38a670f8e291efa26fa779cef31ba5437677990dca1b3436486e5107982a3092882cc171845440e60a8c22a2032ff460450ff97fa301a87ecbd31c1d43ee5d88bc6a1f32ecc5e250f797622f1287acb89173d43ce5b08b76a1e32d8c5bc50ef9c362d326f7cac31bdd43b65628deea1d72a6c55750e995322aba873ca9b156143965378a829f173e2c52f50e39f162972709c9bd1c51387e70f8e13132d387e4c989aa9c7331dc71c4e1d98ea38e2713cc7718f538be63a8c7aa1c343845234dcfa1c229127c5d0e11f162922715ce2b145943868708dcf1c5e389c70e8e1f13e943867158a30a1bf38ac5174e3998f238e2760cc6b1d81374e62d8dd2a1bb31646e94fe198ae3f8286dcc551fc13bce6188ef2a1b330bc7794e0d985a38327c0cc2b1c19370e6148dc29c1f2f7c7074ddb97ba376a700cbdb1c023e045f24e019c022fba86bcba321ab2e3c869cb7f21a32da47e2cb531be33e0c59f4e1b961e386a711cb0d1c4538965858e249f0b2c1c7164f839c623e0c7c28b051be22c527c2cf8516453e0e7c18b309bdf2b546f74e3795a638da71acad11c693e1e5668e329c63433c7188f8715963f1456d4f879f0e2ba2867cab5219b2a84865ca8b219329d4863ca651f13293c70cca3b1c4336f45134e29939a3dca6decf7f1b7a38a471089ed139638626decdbd14313dfe4dd8f7d9326269a708c92b1c2137564948e109c7338e46ea8f7d190537566ea8c8a9c7338e47bf8f7d19013dfe6ea8c889de73bcc6228f7f18753bce7798c4e9c1b38346218f7f187138367798c4c9b87370c6208f7f186d370e7798c4a9c1f383c7c08be89c1f38045f94ddb9bb63e045f34ddb9c022fc270dce1b1bb637c458e4ddb9f0a2caa70dcf831671388e7118e1b1be22c6a70dcf851651388e7c18b369c4b38947118df11631388e7c28b269c4b3e0c59a4e2d9c5a38946f88b169c4b3e145924e2d9f062cca6f7cdef1c5a3f145714e2d9f0e2bc271bce371c5a3f145704e2d9f0e2bba71ace351c5a3f1456f4e2d9f0e2bb2719ce331c5a3f1456e4e2d9f0e2baa715ce2b1c5a38744f88e249c5736f450e4f739ee638ac7118e1b13dd3dce6de8a1a9c2338447b98ddb1c1e370c7068f88a18b116c40c50c3874e373440950c197b20a2c5eb50bf854e207a747c5eb0be23a3c13650bd9b4203fc06680c0a17703dc7ce4fd5850a3f527b2c81509ba3d9285ccd9f00ee019278fc14b034e0d6c084818c9e431c6438d8f211e3d42de6d080fd019e030285ac7d1104a1f543eb8e8110353b5e0a78ed69d270d6c74950b38ebe1ddc3a94df79bee20526f4c1a71bd142c60d785a09ccf399c4134df3882a140c6f950af902610b444f8e56a15b060c4328186a157206429788a10a5942a64138325110e0c82748ce91014d3b6e3728edaa14f135c40b50a5864a209a851c31d104d42861938826a13f0af4412509d8a86206a84dc53f103542662958818a12f14a440c50958a82206a849c53d103542462698816a11f135440b508d896a2052845c261104142266d185b49b6336c43c650878df6208a842c70d1049420e38a8824a1031c3c4124db39b661f9a83fcdab0bc941f63858824a0f71c4c4124db59b6a0d8a83cc095102541de2158812a0eb10a44095073885a204a838cda7081141be3268820a0db1924410506b9b4606e2834c64b1041419e6d283d0a0cb183440e50638c162072830cda10181417e6d48484a0bb367c032505b8132204a82cc0911025415e0498812a0ab025c409505384122072828cd9d0051413e0968816a09b081c40e504b857e2092824c2c71049411e1628824a08b0b0c41250438252205a820c125102940fe6d2805ca07b048440a503b9b42112281cc161103540de0b1881aa06b059440d5033843e207a818c211103940be107881ca05b082c40e502b8dfa208a814c6ff1045409e2588814a04b12cc40a50238c062072810c4ad1029407e3808822a03b181440e501b9b6a200a80cc6091039405e113881ea02b087440f50138f46209a808c7a7104d36de6db8808a01f1e7c413500d8a4e2062805c6f7104540263d48826a00f1e9441350058f42209a801c31f104d40066cf83dc9fff36dc1b34ffd85920b344184ffb902a12343b584b09f1b208c3b88f3d1e49373601d8039103a0eac40a4e1d9c3a37344e88dd913a626e44de89a913223e326e6c9b91b993fe60d3818c9dff2ed477f8bb69fef048c40a4ff583e607ec6ca4ff3904e1f4c2888f4c9fe3204c2bf83ed1cd13fbe14686a304e13fb640b80ff019a37aa7f5ca4b09c2293274cce9910453fa66db834f06cd37e640b84d91bf13f9e33e868310653f963be8fe38eaa23343a64f899f1224f26e6cdcd1381374e6e98c629fc3) (ReplayFast.packedGroup 6 0x3f445ac928996762d12943cb6f16e23f4459d910aa50b424c45d8fc0a50713fc40c52818e420b4c412527f8ec61d5a7c5c57d103149ee41187b323bf16f479250e39c22438c8ef8a37242a49ec7c551df9b9e3e2a90ad20b144537565fa914517ed38464f48823218a27aa7e9cfd3103d478e8f18e11218637528f1c81523c6384490a8813075237528f1c81d1baa00f470851bfa37e478c40e50c197b22f5c93e90c123be207293ed22d102549ee71590e0a2e345c44105279835647aa93bc0f524a949d607b927385fa0b9a938ccf71d2949be7f58a24a4db06648e7900ca4d71cb43958d9aa4d3040c082874ea4cf1f4c36d87aaa4cb272405889c6a4c7208c40e85c120ca360c805526190320f7c7eb525f9046115c92ec5bb1e4934f669e8d171b2d46a68d48816a35b206c40b91d708d646b470b525b902a137492cc48d1ff5495e6cb8f0908d239e2845c08d010e422a8c5d18b103549560249250a4a71fdc36787aaa4a300ac828524f904620746cd913f0b82360c832524d904e1f548ec524b913a41ca6ffc8211bfe49261f68f26a48f227c77e5245a47e227489c5243904620646858d0f08ae44fc6b28f5ea4830bfc17351399032152c89c523f9032152c22b8f5e9d5f1dac757523d8ee6208a91dc8150ee2116475052399fb235ec80e523787520e9482880f5102948d640b804b102e0c2406981011bd548ce40a848d244148c62c88589030a03a440a4d5da01a357484c522f839241aa916d22d0d7e0a4c40e522d8d762082915c02f20a134ce69b8d3320e948a66cd85c120c9489e6b190a6a44b1b2480951d3a3a64192911c2371b31374e03b8dd2a443205426c84531bee226c846521f80e647028ddc1a52375487626c8d9aa43716dc84452199496050c5264f739fd628e486a4dd9972a2ea45de50979032425c45390989c3f387c6ec8f72a42f37341d29058a39f064c8e78818a42b37546e68e10a4272dbc908cb4516b1483e52584ef1499483660c872d1835482e525813d149948268f0833723b136fe4128dbf10f6411a903cc01181d48163c987910e9d475e8eb8816a35746ac81351d59c5e38727cbc8171f2e11ac8ea5203949613a4526520194e629ea8ffc8171036117c8478d611dc547f640b881b08be42746b0908e9a9306ac0c24f1b976a3c6c5db4d519aa2352483451fb8ed61d3a8fccefd1a963c9a8fbc5c50ec646128fac199032620543b58df6a3e707dc0f88d94a3e3052c0a68d94a3df06840c251ed8dde40328f5c19301d206128f4cb8d1729479e52584e7149947960209042a3c72c047698b02a3c31f4419f8824a3bf2f5c88d8bd8a3bb171438151db90461b3c3b184571d31476680388e72025475e235877d1f2e4756695908ea38b15248e251d39136418a8e8c4570e3e402a8a9c81b0a96454a8e7c459102947360c9881503323d7440c51cb87ca365a8e4ce8507da41626afcd5f1ebd471e0d5809ea38b153c41951c3975a2f028e0c06720b946fe5809157160546f60d591bb820606028dcc04b224d46de0e5906a9d63069c75851b5850a09ba8d9d0211a6240928d8c75f0ed220ca8d7cf9f0e9d46b61fb8fc09ff73fec8d5c8a71e7d46a63be8f96a34f300c8d2cc11183d468e14f826c9f273e4c6cc51a1a1b23e0476090db1c5e3b7470e519f83263c5276bc14f103645f44518ed6a33b15346cd519b83ee07c47cc519984e622041375197890e122c6cb519594f62a428c9c81d07461dac8c8cfd9118a40628c7c3e5200146361f58650a31715341fa9094a313204c40e83a11fb2457c69b889d1e6d461e1f09000a30b3c946af901ea30706044318186a3030e8c7ec8d391e7d45fe1cb8dd6a2fb206c22f854b213945ee6b28d59213945e67328824a2ef20743b191758b8a45ce80e8d3320c93bb64108e5b1cb20fac77651719cb2366c2df906ea2df208c3b186c722b13b5e0a78ed7103545b641085c50f863c9a8b5c81d074a1dc480e516985f20b9a8b3c8130d6a0e948b2c81307da162483b5163891a128c7ce8814a2c306440cf8e749daf117c76b515f9a6e34cc839515da01a35247af515b87ce39a28acc823225a44fa7eec8210f863f728abcdff038620828aac81d05e200dc829515388c642728a8c14f2241453e3ae8756a29b15f42448578a2970e6c6eb514981e636528a3c4950922365a8a2c6eb104e0acc3708824a28720841f287c32229450641187c30b8a421a88ac8210b8a445289fc823203e40a42e0913d88ae366a89dd0291afe3c9289cc457212d44de36586cd1b2d44d62dd9088a26715f424b8578a26320841f590991aa241a2897cee311624252896c71d0e3e366a895c7b5200936e66dc8812996b205c65a8e70a253125c3b28758a24f00ac0759050a24b0ac41578d94a07b40f44308ff6a24704d409c8d98a24306940c980e903193cf679e8822a23f209c3d986cf20094476016810720a1446e14a86b7104144660fe81ff1b29445e36b86d91b2d35d627e88189ae335c46ba907ca22b20843518f26a227204c82d885120ad44465c88baaa21f2e445d2510d96d62e02885cb4116a93e165a08b5a9f0f3e1c7c250c795462ada867caa3157938c67c48a8c9c5b29dc5464e3394ee2a4a70cce1914cd36f66de8a429f8b28a452150d39b7a28f286aca291479435e86890d71775))) (q (q (ReplayFast.packedGroup 6 0xf7c1f99000a323464440e53c3a506372c2b681809f8b437c7e251d9a3b2209a9bcc4fb26f14f060d781a7250b4a1440d53bf834e206a9dec50b0a124eee2fa85f31b2d4ee63e89008a76f1dac91c53b58b8a1d8c80e53b38f6e401a9d8c7d5200d4ebe15582ad1b294eb62829004a75717143e18650a753171440e53a790320fb42c48f78a74b0aac91753a3979e376a73fc8270dd239fa7a7c8170efa3d3a9c8d39110454e860259050a73f365c70b846509f24e329ced125245d4e669cc8826a7371b3c3d99008a733187c3db939789fa49329cac3a52186414a9c9d2391b354e468968457210d4e3e40a839925d14e36228903aa717209438e85cd21014e26680861d0b9e4d629c3c82706ae3d1a9c2d1d9104d4e0e3e0901aa70317348eb8d9aa6ff13f4769537da4ae365a99bc819266e4032936c8190b1a116499b926ca6772054411933b25d212647a0537ba676208a9bcc3e51f654dde14f8278a6eb205c026830f1ce205140a08830a4af340c67f84f924ad4dce8619020a2d717148b553719e823d2a860d0c121fd4d562f5881ca4a303ac9285357a6ae4d54418536f9c423864781920b146d4d7e9af8fcd10414db6052884d01514dae5de9369a5ba2f2c70053678e4a306a9b2c04d1dd1487626e921ca6c7143c2868d96a6c3358c6cd535f976a09a45db535d939202cc4e34de78fb6379a9adc7bd20354d565b2935516cd4d667a085bd21114d5e5b38b650472207a9aac23b103d4d4e41882fb027639c29a8c5f31f1d3c2e2f68f0aa69f013440b531d902e040c98e534d882e1054784534b8d4e1a729a4c28110414d1e058843b10254d1684a88ad21354d0e27d83f7230d4d0620683e109f63eca99fc0f101ea365295ed2bd10254cf63be8e170e994cee22c87651e494ce6724918ea66f22ec7a8533583f2207a999c81b150e3f3c998ca91154d4a7e40a83a5253d38a640989a51c51469e7c092db234d49263db9248a08f49244104ced82d6366284fd09f19da411a847c81709b2117c847532f9032152c84b532d8ef21e047d54ebb9d76206a995c62f0c66365a7d9c63307ee40027d8cfb11f654ca60858c9f03de00b49924fc3955a3f0c5438a90a64f06fc1095325a0a23652991c2cf10613a9e54e92c3153d4b969728ea6a64320747df887920594c7e96d8c02a63b0c0c6f5531b8b021db480d5319a4d644b4412931781a236fa98ac3e91b354c4e168872110494c4620b84151b2d4c3e2888ed38faa1eaa8abd1571da620726d7cdaf10654c360268ee0998b209484188af21013c3640b8f0d103e205c02283031e0a3314763530b80863a426dcc57f07da41da742ce851b714c269358da51b314c1e28287b70f553cae40e81e31e554c163db900ca607173c84453019b76366a97fc7b50f554bf636b9134a5f3173c97c5039903640d442a9038a5f7010c051504f902e413c4258fb49e1b013478651358bce44d297cc5d1213d3abe2f58eaea5ef1d8c927525d9046365c88b925c9d673acc40c52f5836237aa979c6c90fa21eaa978c6c925e13ace2828f78999b028c666809ea18b43144114d739a4635cc75952f18fa23ab43d552ef850a09148cc4d81a0ca45cc6c052ed903a17143b1906522ee36066c08d9aa083209c8f08631200d4a0e94181511035334682c8cd120ad33765258a4d028e05246cc4ff79fee337482052eb903a070481852e9902a11643b29020a5cf0d7c1aa9004a5cb073440f4e29a4ca38a2971ce4323694b861ab911e9f1b208c2dd8f8ca09b2074826887f205d43f635886bd1065468641087b71bfd491e410924720d938ae7088a39102e2054512920b1c56290452a4fd39fa64682860d0c121f9370e7e98dc29c03430470050df9c22437a7c3d1bf1f0d3e0e70891bf23c63e0c5ad4e25a37e3892865ce1123c6432c55e4e23a37e388a877d1bf21dd373e7088dcea5bf38447154dbda3c638446de50e19c224382718ce1123c638c2864ce1123c64322868d1e3237e38448684df1a3c638448df8df11701434e8f18e1121a5433670891e3219944068f18e1121962ada70cce1123c63862710ce1123c63882714ce1123c638a270fce1123c6387a7c4ce1123c63e2454950e5a1c6439286ccfd321b13bce7e98ef2a1bb3f4c86e4e0d9fa638327c0cfd31f0137566ea9100a1ff375487f4ddba182376a707d0c117aa383a96ecdd517f14b6e6ea8bfaa5b3102c2078d96a5af1af480d52d58816103c6f052d381a24182968c0fd02023652967c825259b034c81a52cb9042365c95c85b91e4d4b26084810b1b294b1e7e18a7114f54b163ad876110654ad640a8f65073e137495a52c38ab6155c6cd52c1903213dc95fc54d1c294af682a884520f14aee83688c520d14ae6315862d1b2d48963e987b324494ade40a908d256b22a479f52498d4e4922959c81d046200cc81752b18efa2092742ce8510314abe41385110faa403a956c3f50cb94aae40c83eb0ab23d42954c0f11f394a9e40d87d308d6427271fc35b1c7d49ee88b927b1b2d4a960d28188a547170c6cd52a1902a0e6494fc58920414a7660c926b18354a6e0d38186a533478c7088e211e0638647f58a38a52f1b3c3fb9008a52b064c07b818aa52708b41178830a52338ec0e39016a51f205c0d280d31f694a3627e8505103605440d2818aa517) (ReplayFast.packedGroup 6 0x52d44c88b511be153568f89120a9a747f46d3926aa9a31d9424b874ea99f47f482554cd904e189c88f54cb88a24f52a64d4a31322434c78192151c31531e36d8fe4a19f433c71a53ad904e1ed49d654c5903a366471d81bb205d530e3b186cf0e9d530679e85c5203d52fe6718d98a97b0e8c6cd54bb8b8a517aa5cc0c501864182a5bd4b7104a31943ee8c66a96f31949e58c66a96b2deca5a8b7b0c462df2a5ac821048a2df27e1ca971f8552ce1f394b1a94e52b2986d30d103d52be41387f90db64042767c76b1d9d52b673488991cad52ae14f8cc09abf35946af4d378aa205bc40d4f95903a3e5469b88cd20c5380e28f8ff120ee34bc70154a9894603bc40b54a7a01a380c84c54a59042186c3539068a94729849418a62a943206c5448a95258d527e144826ea93b446c40e53e9981e2ef49f4549b851251ea990c03504624c82a4cc36106ae40228d3cbc1234d525e98f8c10a92b522c82954939cbe3bf2a48c8230e3a407a8a4c0fb2291523e3538650a91b431c7c3548ba18600f440a5489807a41daa43ca9d02da2a7aa42c0e903264a32998c16f14e22a7c53d9330a907069c8c15481834e03dc0c98355031946ee1ad91baa8ff03f40808e5ca8fb0a7c138547b853e09d2a3cc99113724994710547786ae46d2a3ac65d11ae196a844cd9726564222a39c24f04d94d2631c86310c3e4d2413a54718d5648b413b546193225182662ca7d152250daa33d467198951be96e8b5ca8db208435a83ed1ea5331668888251a1a33148968822a34f4e8c8d3546b850a09caa34c5e90bde365aa33c5cd104951964118763203d518e28085031b2d51864dc8e1ea8bf20843518efca8bb1d544678752a8b71df43638752a8b317cc89450b7a24a42daa2bc5f70bf241daa2ac4a52075514e76c88cb20f5435e07f81071cb9478e14b827f04e14f6613e93d8a37f38d45538aba9c230c6c18c818299c333846cc53e9a6d23002a26d44d201d492692488209faf3f5c9f4544f90420fb4a274e01a1c2380470891bf23c6435c5e64e35a1c238d27c3d0e11f0d38de8708e36a1db43848764defa1c237ba6f8d0e11be1514641287d327c1513e41087b71e4d513645e9008a82348f4a08881ca89706940c05449808e4142a23c32b065a4fea6dac32d1b695116843913b1aca366a769c6311da5510e941850509fa46ec40d5441904e1edc30f90129cfb209c3138e7ca87f01348e3543d904e1fec318900ea8771b4c9c6520195563f0c7e792009a97352c32186411b0147f698992811b314b0e9618818a3ff206c8ff88a323f950e652584f5149950de5548a711c594c269409308a6c346cc9b09024a86b0bcc91e881ca447209483e88dd210937065b28b671b82488aa19c7b325e54236846889b204950c66868d1122e14c5698a8820a85f36ac6cd5309a6264c22739ce59256e0fd47395315a62a396aa16d3c720194f76410866727b950ae26c902699a7334c81b5429820a3bbaa13c07526d93e46a1287aaa02f207c80b884d1f215096284850b1b2d508e0d78186a8432d9467b8b66a83f114c2a584d920bd507640f8309009a4052a0dc1a72305506627e9266a82b50544125417a7920b543aa541586123a02a09c8270c72403aa08c2f710461d9440a540f853e012482880890145438656493c7158d37566ea90e1281a2902870d0e114b150365258a4d147221ac51b53c9a792207aa05c40f229550261a982412369501e41184590b8a501680588dd1e493eee7dd82fd20f5500e6e28465263939064098e411b293b9e27b85050a0e206c413833704820d4c7735401902a15f49744e81904a0cdc74053ff8bd61b1c3be87630eb1495607d9254a10f208c84388c720514ff640f804d053e40529fdc13b026e20c29fcc3e320014fde419854f0f7642629fac757116a1d329f9ca251f8a205452a8a57241628dc86a53f183263bc67788184a7df41a495d93ed851620729f5c29f23e633029f4cd5d1b3545a617591689e2f205c70b8f16a7cf18d473b4d2b902a0e7c69553e5902a13649f1c45520494f86412846b0efa41f29efcde51bd54f762e19246a56f39646cd85cd0cc534ae69592b6a7b7353c83a53d9850e20c29ebc63f1e494e4e6a39392a1cf1ecc96d51af8eca46ba875d0eb21ce2a7454f8a95151221cc54353d590461ed479253d38bea1d3a6a3d0731a8e41da9e8c14f253538963e18818a5b7209c80288c12011383e70792daa1ff383c87f4e359c6a38926e7cdcf14b137568708a5aa5b74b6c6ea53cfa5b6301270dce0117722f32711ce23237e386c5a753cd9c462d2a96ece231691380670092dc9bb72f446ed53c9a79220943be830f102d4f2e3ef833f10354f26185881ea78f4f1c40c85910336204a9e3c8150b1a20629c8cd0b27214e7e7a0939ea73b329c9ce53599a0a4d6299ecd0119fa17d499e53399a064ce293dd27b10453b5e9418ed6a26344c440c53899a0a4e22970c36125c1410619b9040a59f1f5440d87d123c24b3a94bd297104d473e0c98199239e4092991c1930332473c8105225a44a209a922d245103148c62bf9230a2c7127c8b1515186ae454288ec1ef22393e8e7d1881c9f73209419b8fb89bc7327c6f153a583e64e9292bcd0724ad49460239250a5fb18ec97e4f579832306c7ab9322a5774aec41053c589f6)) (q (ReplayFast.packedGroup 6 0x1fe441182db05aa0b7c17082dd103e49cc41294330a0a206289cc81f2272209c679824f0482208c16e8cfb2a4645a4a9788190f864f7485783ed04960b6c16a82df05c23e9493991d5104a39747cc87db271239ac0c181af278e3f5c75891aca273208c4138cf3049e090467d952322d254bc40c90af0f860fb489c8d23103e1d2c3a282dd1032092c16d82d505be0b849e48fa524e6475440b88251cba3e64a1d846b0fb639ac0c193e11ae206bc9e3938124c2365aa97c24f0482207c20982db05aa0b7c17082dd1f4a49cc14f8817104a09c4916952f103153e61f68dc78f86371a8b4c823104e548c679881b05c20b7475882e105ba0b6c16f82d5103e49cc4129169102e093c1208413053e09c491688192a5f0fb43e18ecb1e4e380e2de92d8a4272d4440f881d167a3f4490951698606207a679c81f19e6548c41182db05aa0b7c17082dd1f4a49cc40b8819104a1b1c3ed93e10b9e0a7c136840d08224e7a679d52310460b6c16a82df05c20b7440d881f2142209c180814f214633cc8b45523aa46207aa1dc49d08ca50eaa7dc6a720ed548e41182dd104e548c40c87c319f60b6c16a82df05c23e949398817104a1b1ca7d881b248a380c1258241049e522485787db23aa4f847cc85cf2306385ca974e0385be0b6c16a82dd1f4a0b8493994fb1036209ca918cfb104620643e1924507da206c41286c7102e1f6c9f0829f0b9e46dc1368fb31c2e4e7c6ce8f99230654be0d7918b270153ee17082dd104e548c758548987ee4fe2a91ccfb104e207ca918241049e208c16a82df05ba20641f687c30afe42bca4494fb201a085ca978e03245a09c2a91c2dd05be207ca91861b053e09b2a91c2df05ba207c67d882310320fb43e1857f29f64034a97829f04d954be2bf88230f860fb416f82db05aa0b747d28817093e0b8493988250d4e1ff49ff8e02aa3f434ca8f4cfb904e33ec1278241104654bc41286c72a46205c94182db05aa0b7c17082dd2792207ca7c881f104e33ec12782412a56208c16f82dd081e104c14f8271245a20641f687c32a32518aa7cd183030620640d793c707da1f0c758881b29f222ec99b846b0fb61bcc6f3952d20f933ee411952b25060b6c16a82df05c20b7480190a319f633cc40f91699e7a45a4a7a8183103206540c7936f1062171414b826d04f21a5412d9046a9eb104ca7a552f85fa207aa95d523102e209ca95952f0482093c40f82df1046206485793c9104a1b1ca7487c327ba0fb494182db05aa0b8416e952522aa0fb427b857f29c6206ca448219042e3dbc7485525a306060c0d793c71d62206c45d94f90fb64f8499b8de70de654b2a97d52b1032548c40b928305b60b7480190a3103e33cc16d82e105ba0b7c8b48cfb10461f0c1f6928305aa54bc41188250d8e0b6c17082dd05be45a467d83ed05aa13dc28085032a4a206ca7f86b50b8a51a498194f2a9ff15fc1f6881d22aa538ca448219042e3a44a7f8278aa5f060c0ca818f26de20c414b826d04f2186c13d9114aa5b1954923552b85fa207a69fcd3f1b2d54a691686a704e1549e0ce818caa4b186c14f826caa470c0c40f50af87da42baa90cd4d1b353b7635a85c5203941866e290c520c13f8669b8d989de73bcc7f08edca867187ca19551f9e0649bca51528796a2207c5a38b59250d54762e28f26a923208c2e19490aa374f7498a55198b7a3c9aa8bc4e709d2366a8f0d1e1066e4022a8aca9d154d543e30f950eaa27369c6cd55118e8a1d1c802550f85c20b7416d82df05aa49cc41292830fa24e12700c2db05aa0b7c17082dd24e6187c7008824a9c352b4a708e68aa1b163c2c38832a9ef13f4700c7d327094b2e284850b25954dbe40e916906024dbc7004cbf997e53daa85cd2920e9537ea6f8824aa1310441cd90769f071f0c9224fd38b7a411a8f7c18f23dd475640e802f20a208647df4edd9d823b748ea50dba1b63b72700d3d920614dbe18092929bcf206c7d29273102e379c4124e03903a455483b8e0329160a048294e29932238a2a51d4a313224dbaa5ad4b5294626447005299a946264494c54b7a96e3f4a886d4b522194386a51899121c23e0a865c9912946432a87ad4b521e93baea5a8eea9b7b26446de4e319322528c71850c99322528c86450d1a96a528c4c890e121a1434e4c890d2a19b2644a5190cca2032644a5191009c332644a518e189c4326447104e1f9322387a781d4a31e053e26a5189911f114396a5190e4a1c7528c8718a6f15093b06a5b8ec09dbb52dc76e5507a96a2e12a82d4a314d9540ea518a6aaa0352d45c354ff81724f62a77cf8f0eb153f6a7e881d29de40c2a7ec6b5075241da857c6b522d95226818922d103a4554a448fbea9c720742bf8ff129c642baa7dce15104535ee6998e591b3635ec83754f985b60b5416f82e105ba4f247d29273102e209423586c728a553de01f9050a143209c850886f200553d614f826ca9e715fc24f850128c64b641cd914b086a41dc78980b1053e3a42a78cd5d1cb5529e6be94a6a9df48b4a444e039afa380aa76c29f04d953ae41284611aca514aa74c82508c21c7ca29519d8a964672a73c02f2211539603a80a0a9c7522ca70d22d20a5537e3ed93e0a9bb00bc88454db805e5122a6cc7fd082615e2a6bc57f0d4e104c7015155903a0a248aa4df1a946) (ReplayFast.packedGroup 6 0x539605994e4ab07206c3ed85992b0556be2cc84f70af13efe7bd8ccf20693afe1458ebf2a5153f6a7e8fbeab5b2a9c86755ab848255ea898d131198938d65d08ba8a0ff3964896907f1b3537f61208dfca197432c71a55a9829e069c7db4db99b72204aad3c8230ec6171479255a5a0c623348114f7d9efa168aad1c40d0822365aad0c2851c864662acfce171cea0fdc9e0559d86ae055c8cd8e5d04d9566e605882510462ffc78e91a4ab3351a4a758d96ab1b1ad43b3958cab2f19ac83755959e0638caac9c1e11e753e6e99f8f9aab23069c0a79182ab1f29c4880558d8b1e4e0aac5c7e90f5e4022ac4d425288156161ab9584ab0f38ec8175417a822505c3638822ab0b053ca4153e1904a1f6c2e786dd27c141fe2e685c320fd560e2359284ab035524aa04e2b9c56540a9f9d3f32a05541e5b89506aa931d8c25284a728d25522abfd33f1ff155f620a93ba99f7127c67d5131aad22a9a965c8191afa4b2c6ae9130aaf70a0413a55799b2a47c496952d78fd21d9c2c792d6a6633c0c6d5933119b955de4e480b7138d55d62fa85f3273d55ce0d5818caae34fe46cb4d1d9b2e347478b556fa2a6366aab6c36106ae40143db8826a7ef4fdc40c556b9b523702ab4cfcf1511559e3b186c728b955963b1945aaac74cfc0c14fe1953a2a7c0b68fe0a27b44f47aa55618362027aaaaca89154e50dcaaa8ea6a18f3e1c8638a9d153e3a9c0b7816d1f8d557e54e8a9f02de05b471d555da79e3042705cf131c15556e0c7818caab31034208942c9a9b13e46a65557967a207440f8b511fa24432aaad2031e05554e6088ddb263d346668c9076aaa33f5c8b4d16920ed553e0f0881eaa9b289440a88171472482ca9c554b96b254f2aa4cf412a6149de0fb9276aa8f2afc71b5545983247f460d4ea9903a00dc754554394aa540aaa0c75111be1d32975c22b25d5439e41386cf21cd54fe7e48a4caa7b2dbca83553b904e1edc2859004aa672a9ca995539a1aa3c0aa9bcdcd006e4072a9acb95175154ce5ac8abb1c6a2d12a98c75311721d5aa79cd4f0ca153fe3b186c7296e22e43a94ef39b3e51a26e1cc012746303c98f8c1d1822370c60f8f811de5538e231871f08ae152c82f55259e0629f29b7cf031c5954b65a38b589bcf2dbca838b94a50f4a1ca83551d8f665472a32c5c528c954ae3d987aaa4c32aec71a53819e0629f45484d71903a00d41188fbe9cfb209ca128e7ca06340c440e54b78d8e49fa909d2132a0d40c68188849205d43368668f86a34b440c98f91a5296d53861d08fd89aab3064a698c1a9a9b11a49c6511d808e4472739c5c50ec639ca6a5cd4b10455156225845d28a9352e3e1916e9c27384c1d754198f6e5062884c02d22113f5614487630f863f747ea83e528d2352aa97c8230b8a1d8c3e18f24a8cf3f4459d53078db61fe43e893069ce7115c3815451a6ae4436885910ca9d716e498151a9a04234f499b544389f213ec6cb52b58cd64aea754c81d0512414aa87c5c30e0551663fb8e7ca7df09c466093ee9eef20643e18f769a6f2a7469b8a9e9cf3119c73c5139a272205c181881ea27344e430d9459104e093ca87513985ba44e440a94591d520b7c16a82db256a208aa87c2df05ba09b414f881ea56b2054246881907da3eec3e192e910364ad4a879394a8b344e440a881907da1624a2c8eb310454efe94184fd277e0602a2cd45905fa207aa2cc2dd103244e440a9459288646a2a2cd139102a205c246945905ba187c40c87b70b120fb417093c929d651440c09283235134d669a9074a3534e9c4115131a262366aa28c8250fa2205c36d81af034e206ca2891a91f2e39cc2e78d1d0cae3ae475e51d5834e060290dc5cb24353b4640a83a50ed63b429f2c815091a1d949f25459a8b244e440a82d505be475440b88190b121edca3382fd103d519e41287d128ce208a8eac303103d516689c881528b2162440c5459a272205440c83ed28b2206c7dd8822a8b351640a78826a8b3516416f82dd23aa48b479d881ea3ab44e48ea952f10320fb441393c91a9a093c1208d551045353689c91d52a5e209c16d82d505be0b7485190031cc23cf4a338822a9d7205424688191bee114c39994eb1ea1519e40a848d104a20641f6876508b21b1c9748ddd1ea23a24a3393952186487440e82891a9a53828eac8170606207aa97c2fd103d4ad640a848d07da1d949f292b525d239649f793949c2317147a952ad8cd64ab2a44c50f291135564128815091a1d9495a86c71e5a396441288150e3e1154a298d551bb933ee3fe85990af1516689c881528b2162440c5459a2722054a2c881907da208c7ddcfbb103144a636391289f771f0c933c459266d5166413945905ba206c1708eb09c03205426e839f1e7d543e129825b214151664119139102a160c24b87fd279220641f687c308b24e3c80694630da25162a16c819273e365c40b84f908a250b478a4cf388263ac2a8fca372a3e205a89cd1390c3e208c89c8cf32a1e207a8b4cd2f1cd1543e16e82e12a1e45a43d986cf05b60b5416f8fa524e6380414f8817104a499c3e9846b10321fdc7dd83ed19f609b4379942d1c2145a63d986cf0ff21f543d5550f89fa2062679c82322721ecc40d8cf305ba0b8475881a70302543c40f5523853209f41384cfbaa523304a274cf3a272)))) (q (q (q (ReplayFast.packedGroup 6 0x45dc2e293fd224e3e8c80e92e521864d64a248d971cba38949b1918f1031389640d8e25066e42948fc9319247941f6b2b907d103606c4748808b2892397406681531fda04cc85e811509c24314812857d1031464e8c9881303ea587414f82712a52208c40981f52c3a1d1c18190d705ce0a7c026916b04063a528c9c8251046204c24b938923265894b2952ada1860c0c0fa965710460a7c02695b5051a022c40e8e910b8a206c811962f255a3c0667b8ee0a327207435a916ba2d6207269ed61d103a07d414f8fef0e8e1cd424b856f0aba208c40e90d7049e07d418185c527fa449c80e92e526b234f47bb507d904a20743ed92ad20fa118c7708cf72325429619b8e91214a022c0a994491cb94ab63ed92aca32741948c98f00acb307d4b0e829f04d9595e97293fcacab1f0ca035373838e3662855c81908a640946b090aaa24f36842278e5d0096449c9b99050aca720641f6857d1eee4e3ca31565187da3dda766c823225a40a4a488eccac9f4d84814564d8ee2116474c540790461dc4a03564ba77644a2b0dc8270a0a1edcb0d56498fa23d329d8c8270a224ec2b23c10306b60b9a674c13f1b3133c66788ce8ac8b01147825643904659063b286cf1e49412e16782cb10613c3e3328e5907463c3a674cce920954ece413850527653e8640e85ed1f414e6e9cd8826ac7f186c8c64e6382ce4a4a9bcc41526f14cc67768e5926613bee30d90251b1646cc40c87c322ba3d7c9b0926b1b1e35a46bc8fb910363bec3618e631cbe1fbc9c15621820e58828e9d1d3103958f66e284c31bd558ee2768faaac733dcc90a9542ac6f03240994f0f9e1e3cfab1ad093213622fc40d5367a6ce3062b19c1f5234558c63e18dfeac5f208c22a871f205558b63fe93bb0d3958ae7d18f40ac53207446986291b923c2c7d055e58f865792b13c81b066e034c7bd52cd90360cdc966562585e23e927b9cfc52a863dcca8155bb99b656eaa13c0ab284d33be6748cef202d588e14f826cac4303fc6ca561f9032204caed94f91c9153be3b186c729dd38ce5388a7b1c662062b0ec3590ff2209ab0dd00711ca4012b0cc7c308a20fb42bf8526ac2f55346624ed9954e38da841d08311623b62705ce131c15585668584571c39584e2ba85770e99576e409840f2bb544be897881aa0e70e84839547990262694a3c546d91a251b2b08cb732a01583ea468fcf103138c640c8e311f9e52329e1c1ab278534664698d191b914ea69d4901cabff4f1c0c995ff2a11583614f8facac17462c6cd56099b82369ca105607835e460a999ca7b2665552e40f8b511fa2552a7acd4691eb138e62cc849f2c0536de36187d90b3e36da85bc1f1216d3b067608e38ac0b17ac3fe8750ac0715fca6c56019f3255caaffc3ed102557c6af88818abfb206c2cc84f722f957eeaf3912ca19742bc40955698f864ad2867d0cf2ad2432aafcce3721d94ad61f592b49b0347e46c08efcabef2ef46ed55f5a79a2d72af9cbbf1bb555aeab59420a173055485c55f187da15fc6ae517d9036117c2a5917ca31b19ac8c655ef91463b8aaf6d137226a365aaf5cd9d1cb9565e1f49596abd3272478889c6abcf0fa43358650abcb365c89b95e388a23c92af0cf9903260632a8ac4f7233a42aa719ce33226143d62de9302a2ab20740f591549c3b13dc8ce85309d47115c7514e2f9c5e3872a6ed4dd21e9488e2e69222aaab5554a8a517d9dc6228c8be55dfa6664982aeec4e309ca20caaedc8130d6a0e6c6dc507187d60fd483855d99116400aaebc1e126ed53e640c85010afe53e2ab9c19301d255caaeace1f21a9574e5b99504aba32e8488755cf84820a04137556384960934ab155cd9cba3992ae5c07720b957263e1951aa54b03a49524fdd806e0a2482c5113903214046e35553977a554c60f5437967650da82dd05b20ae444c7428fdca07f010c81f55c7975e2f02a1bcf852a0e2d448854e5382aa394aa2fc6a328be4cc6450906e9ca7206c0d88e52aaab2a2440d9555266250daae2cd0f1a124c52a44c40b291154fea9f8a4a9f0f30649848c1aa4a71f5492955179496545c52650f5853e388e72e8faca0bf115c82f50b7849648ba75fc6a71d7d503e0fb940e994b055c65290b6a8ab1b7c2809454a653328c6509328a1db43b47114def9bde388a877d0ed21dd389e6f790ee9d833b047134e2f9d8238baa80d50121e95306a808b9aaa0b54045cc4dcf9b9e54126eacdd52a0938de5608e36aa07295ca8154b1a962204a6bdcd7b10415626ac48826a9af535c409558bab16209aa8ed51d10414efe28293bea9ef53dc4135509aa12204a990d321103952ae20994aaa903053ca40523da47a53029c8cd0f27214d666809358a67333f499c539d99464e726a6c6cd1a9950ee27c943aa15f42bc41054ada95a204aa29d45310493e566978f949c133c4c7044e079e26381aa73c0f529cd563eac78f86a34f2eb48d355c3850a3f72acccf092b3151ae120946aab83053cabf55bf8c22183c8e2530b815a4c2a8bfc3b122fd3dbe1208285233150c6409907528623dbaadec8130d6a36e41cd9462a0d7071483555bb9c9a028aa6dc1ed29b5371e6e38818a31f0fdc8c755b98d724d6aadbc0eb01ce3652880d1011f0d56d60f08289293656ce443947cab634e247c754db81d6536aa7ed4fd1025) (ReplayFast.packedGroup 6 0x5a6a9fdc28304f64fea7c9cbb726be3e4ab36c0ed1029336628287b52021335640f8cd519b238ecb3656a390321ed4922569d903e07d4b4e56a1808a39c27bac81703563dd2b4fc8150b124ba2b4ec30327f95a6e226929ead2f0d6cb4b5699853e0134666569783ea53b2b4ac8992031502e2f78f8f28155a4e14f827499773ed465d8dea9bdb37b43a85691ac7a5a3e4309042ad1b104c13a53b1a762209ab45c7650ec6205401b881cac7358e49f95689904611643da913aad0f209c3fd863127634ec447092aead0b1ed480956839f3246f285cc06b21715a0622c87b5205159fe6ca92d1009604ca972d2e5202959f64129125038e50528fdc49723f534f669e8818acf73cf43da90a0a5fb1d8c7a552f9aa863fac9f95539946e205c40a8a231fd654e297fc2ff05524c4497f92f9055203b41a982f12482078c40f52f9903a4be497e52ff882e3a5c20a9117114a398497f8818acf31ed440c56778ce219dc4195317904a0cdc98b565d8d8e5972b3ace610faa428a981c5bb260539be41384fd0fa639bab39c3e5212d59c63be86db1d5d415e4098033015a415ab37d13124c13e2e7428f8b20194bfe28292feacdb405c7828043009236640e28d94a60b4c1440c54fd9bf653f2b35cd991c76071c80b504f902e448c6cc80c9209d4f5622c93d4a57b01b495e52559fea49527d1c0c71f4559a609a9668a49320843139248acd3031c7da51c180e24702b33c7b5222e1eaab32c06b2579598e3da92f38c624bca7ebc5970b3a3eaaa49cfab2925357e8ae8d5f1b35565e40b8303009a565a6f6c8e30e9d4ab6956860f1bd956fe40c90992b7e3f5ab30d3c7032641dab2fc0e92952205cb2ec77d28b93a1e6ca8e872ca5596e8a293f5116e393c4115653a5a24e82b1cd0df102e28e452096389d2b29eca508a972401499e40c858924cd39a640983ed0d4e39a28b5d3350bd633029f6c6b727d936166ca80491999332e665826ca8cb51944115309a66a0784a61881ca263518486f8a412a8629f47c491311031488640a848924413b9e1d28771096d58861429376a003140c8004e4f8eca1d3aa1fc29f287d338e746865eabcf1ad4af356278d6e0a146c051cb88a2472aa79c81307d253cc7345617ac2e38da867d0c9219d44065449100aac301dcab04ce993724994869523d90260fa491e5219a28a569a8a1c8210c52450a93ec28d24f933765258a4d19ba20547f58817243233a2966ce8d013d3a0641387f70c623d0aa1ec8270fa250f26bad283289635d440d50258482504a88ec1a723e2460a7bbc1f529554d6e352935aac530bc493a5407995632b46578f44a6b351a49ac8d96a293452417882e69fdb07d47f65655acaa208a956d1c50c2237b2a19c81d0ee24ea291ec8130d6a0e9483a5649904e39b4b2453d7a45a09baaccce492b315966aab910e9fd30a7419a8fe89d673c146759014ac7b06bcb1e4fed90461d9441188191fda209c282857d1d661f0c22c96590d9e4f5c8024fed892e206441196591fda141491e82a92866209291ec8230eca20647f68505247a4ab27f6c8231fda1d948a2804d104620643e184591e4a16f4a0384f728c6206c6ce81b11e6201dcb145407904620643e1914508b20aa44129407103a0ad4446857d1eee45741f68ecd10264474b005629853e027a77dce5d2c453fb6411876506a60c0c40c8fed247a140428184f710363becb1481b12506013441184590afa589481286c710360c0c4128fb91d024b3419b80d32c4e338c0e381c91c9e333cb108d99028604cab14c8230f86116440e85c5280e1a8c785900b2c523ee48ba918d24d53bee40c923d0a06208c22c83531df60d4c40c84f7103606c494188230f86116418185c5280e402c4128fb91dce4b34b138fa92ad2333c9844efb903a56d4b12881325423d0291ec82310321f0c22c857d0606457491e8efb1b0a0d54b124d85a36642ac6cd85c3201623746c24efba47a20642be88231eee0f9440e85c50d4658aa6c2c8190f8645749b08d851df548f640c857d10463ddc1f6881307ca56d41a9829f103a17147f7962a9fdb208c3b292ad904620643e184591e4a171440e85bd22763d54026857d2cb20c0c1a99625255a46cc9b0881b22ba0fac0d892830a02140ca318f511b3a4a849618813259a56d49b188251fda1df4b254ecda3663b32967c827200a402494192ceaaa72ea4aa98f80a3f3072485a519390461d943639192a14b3bac87b55b98ede56e29b1c2891cba4dda712c1b31ffd40760e3822b04513e8e0769127a24604ca92ad2551b2945ee6b295ef22f534f61f28f76a0fb15f422c9024a327208c22a871f1ea93c061f58530ac5f0fac70e5181a3022072acbc1b11fd943d636590f4a55b208c40c8fbb08b21f0c1f58f5522764d82861c4dd204d5966b2c87f9104d435e3db8eeca2eb45d440e56598ffa5962787c6691e1d59663fc829f009a07d4b0e9659228a0aa415b88251046588c660947304e2435c72e87652892430c95688132a52565c102930cab2f208c40e85c52046565cb178f00acb307d4b0e96590e8e464cb2c81f52c3a1ce43a087470606435c1278735092e0a7c02695b528fa20747f7907d2cb256d40fa961d28fa34f43a087470e6a449c2be8818a24f208c40e81f5053e3fbc18190d705ce09041278497009a)) (q (ReplayFast.packedGroup 6 0x55ce07a93f0a7631b3c9d84db38f86153c33f87271b6546ae40a848d243a46aa865ceff1b4a3e4a84cc8190f6e0fb484c525199c203246cc5647902a208c22c87652daa3e7cb27543d835e16640c24fdb85e23f6a7cbd3cb0faa3b928f6c6ed23d947fe99596c09d77206c40b8ebb07ea1f6c23591ff1f2e366c89685cd0e2d3f6e0f19272a18b3a3494253b18f6a427295ec285257933ce034807120b940461ad9011104633cc40d85772762208c86290111fb6092ca1e882505fe0aa41269647103a49448658818ac8f07ac8a45251ac0207fc9284fdba87a20941549011218a20844118cf310360bfc2b8855f10321f0c91f8fdb2c8e208440c87c3055242bc409957302ae056472a92550d321a34a5d5647903a0bc40f59646a9774bb4a5d538d83d6527a808d0c510424044127861b24ab5a5c40f5011a18a208430f8826a18b208c679881b218a40441ad8631104e495440f5011a0220d6c9c6881ea023209c3ea90110f6a20629c6cf6f1eee204a808c5710aee209c3679010a807209c7cc95d8a5ff1dc49ea50c5904633cc40d8577218a0d549d850c59046431441392ff103e495620988132ae605640ab88190356105c20a8cf3103615c42ba804d24aa368c7a0931128064e3272ac2f11caa490297fd2ff10263ddc40f5063918e418a97fc8271ede207a862c823218a4bfc1208f7d2cce208c679881b0aee445c40c87b526fd599e6ce840f102651dc0fe96009efb367c20588132ae6055c7be52ff99e6206ca1e88250ae2157c2ba8577082a105c97f911710321ed4b33938d08a23d7a97fd2ff01a6206c20b8e97082a445cb3c88a5261d3d7e29c8f5ea18b208c679881b0aee4ec2679c5710aee33cc0a78827103243144118d4319e6053c41385770ae2208c30f911e9a8720846a186cf2759350e0a6814b2232053c413817d0ae215dc6a18639236a204c20791172dad431620b84151032209c41191170f6a4272679c35b19e6209c2b8857722422064409840f0816208c3da9117213933cea1e88250ae2157c07b835505520cdc8908819102633cc120824d10420fb4725900d218a42f488c96db104533ce1aa9121102603dc6799697103d50f6a1e81f5103d50f6a1e83552db2053c07b81a5031a5b7415b90bd023a3e9440f56dda87a0d5407b96d9029e44844098819103e53d441196db9cba093c1208047245642bc40e52c190320f9c96056d990361f6c2b885690356207c02696cb1f823a34a1f4edf9fea3e9278fc2b71cb959266e29284a87b209c36d835b287a592478f80f7034a06340a691191032209c2bb96cd1dbe0a7c40f564986b615c42bb81931026103c205964910423ddc40f543d8ae2209ca1e857710361f4ca099697103d5b5e41388190f6a4272a1ec571082a209c20b8e6d28794ea640e86a327515b5641184590eca44ea82cd06d248e3a1482c5055902641e482a8dcd26454a469488d98ada71d948e74df9902e1df46fc56d1a67e3e72b67cfed2c4a20529ead3d510455b363e893b9117a403ab65cdc508d64c72ae8d3692ba22efab64d28303013d9e41386cf1ecd54ae3ea952aabb3209caec8f46aa57187c367952aad8f1234b2e5147902a451c8104de18ff237848fd56c584825882a53c8211026104c353857f07da529c7f852bd9026393495e8d98ad870f84a565695903a5a54832548ba9162072a51c8271d5a3d0a920c0ed2481547ea30951ea5334a64a518814ad37144467d53cba7961f744125653874a160c21a5141904620643e184571ea235948a05495903a078ca4a5131a78e15fc0c14dcf9b9e292c6ea92df144a288c4348a4c9c0b2074a458e04ac331404b0c56278512589aa49d49310413b3676688149e1f3c3c40a4fd59faa2082867d0cf10314d8e0f09362ac971ff4b255331a662208270cce192261328e6519652acdf3864b3750aba15620528c0d181102957fe35195feac57237cb1556159a265852a8ad5151031558e4439562a4a718c49294e738f8639ca683cd072d35502e67e940aad035a044115669acd2205a984c1f526115b063659302acbf03dcb2f517b9ab245eab12c1e32c493f767ee8812a31f18848c751d1a3a2208a95ad2b5104155a6ab488209c7313dc71c55c59a225712a75c61d29d54c1e30f9306a97752ec4104ca5a7921e0a969c2b102a64b4a772c8271dca428a84ec827202223648025345a68a206a65cccb9104d42e612490b8a5cb4cd497255ef903657bc84e52cd835e4b328dcc1f7237156e62c995b8a5af1ec496b50b7855e42daa44c621291132866508ca49f273e4c5da52f9a5f258e27b9cf7327e54ee69dc8826ad7f0d4c0f595ce995f32bc6558cdcad7b48647dc528f902e03a4947514f8eee453ab5dcdcd20b1517ea2f88209f5f3ebc80356b98ed6123476256b78d9e4bf2b5ac8232d671b3c9d654a7a2d2529a81ed03d10293d2641186c90f6a4562730ce611e91376e6ed8bbd177e3f34b58cb8d221d5abe36493b8ad5b4a0c730879721455aae6d48efead5311546ee551faa3e54e2670cfb51976338269fd42520094d5640f93352c4a4d526a9cd531a7d381e9e38583030d41168d98d5e9b0b0a7c6c25049904a412442f90449efb4464a044ed5902a1dac1d28ed4a16342c47be8e06ad4f309c40f86310c725a5ab52c13d1f695a6e40a8f9f0ed6) (ReplayFast.packedGroup 6 0x64c7ee50c9a192583aa4ed3c905be3b12846d08d10293e9e4098fa7293a41e2a3ec1f528f9558614f9560aa17349ca8550439bca4f2440b904310c24f7ab48c817035e3714b4855ab83c256aabb0c28903d609c2880d1fb1039583eb079100aebf0d5c7b7575d84ea0c641385561809a5582badd4551b2d5d663bd92acab4b569440e4fdf8ebe3f7ababc06900e6090c0a6905c9fff0cf47ff5427834e509a8f2c81702864792b47c8170612034cba681b1009a5a3a8f2c81703624792708c7c31c2145568ab85c522a94e466e68037204133ae67588269e93208c3da86c91e92366c4639390accb5994409570989ee15ecb844f55903a0e847ca9074aa2720641f58fbaa627306460d872b2626292c5268caf2a26355440a84e92416205a6adcd5b1ac63d52748d1851b01330e72495e6997b32f46618e90aeab104c0c05225904e13f430f9224a2171b4440c8f411a7b518c69e5507aa0e2d44885575385124ddaba8c2a52e9f0c1c7ff574d902e013418492f4ae9746e451151a19042187c8d05415904a0724a0a4f5b8d8e3d6aba4d46127e55d1ea1294632886209cac2881aae8b1ed4aec57439baa518486f54198fee50628a3c1eb06a60b9aa66c7fb29993b1e0268ec69e6f204c2098db8a497492c79b4cfd902a340467e8771073a451aba0d3c70afa061ab9fc29f048209e2b9ece2f06be3b02961cd13258552568ab9494a63b205c026931cae7707d479d56718fee59c27aec8190b123d729d9c8270c3e4ecab9cce8d287d5cde40e86b5276d37aeb478deaa48f39649234ceb85525bdaa33cb51103e43c4879946725b94bf699a81e125fa207280ad3c90efa379465a9015102e3c1467591229e67206c19b8f32a76b4ed440e57358d9e208ab99d3fd19d63c12770c28903c251f2a0ec81f053e5072b4ec81f2d3a07d414f804d19d63b82b98c0f71de15cbe40b8a371fd65c72848ca711d293ed640b80e91f693c1e3b185bb1e0d5166a2c88269ab3358c6ac9090ac8b4b44a2554879a6e521cb225083a10620926ecd36924263762692cd1b1a4a409ab96d27d2331556e0d0955aaa3f547c716572ba8c64532a65d4cb10455ca624f87fd27fd42262e79088ad575aac7c95677acee2ed2a6fca89152136d60ca834905ea36d2878d0f116a22d728dbd1f32d894e769ce91b7104a1b1ca6f5223904a1f6c9119700ae4f5224acc5725a8c24352b0ac57f07da1f0cb0a4e23a9b6388ab91c40f08164e7ab90c04d053e027aacec29f2b394bd640b80d325e95c7e41185c10e3a407aaaad55524c1468e99a85eb2346207a72acab31caa49829a5c61b26955b8e3fe96e2ae3b2904aa1501fa03e208a958d1450e9e1d6415492b0a70f209c1209386ae37187c8f050598ffa4eec78496e29dfb208477e93ed20b141063da90412cc62092b8cc0f7277e2062a7dd4fb10255016a028822a10b208430d8efca103209484088e321094ede40e83a5276d5c5e7a096d4aaeb55d49b85393903a17ac40a881d0ed64e4ab8ac82308ae35942aa8553258a40a2b89c11302655c4654a8aaaae1f17ac97e541f88be507ab86c827029e5bda9c9c813103a1aac1d28ed123024e4a827cf75209d5c2e67e88190afe518c1f0845720195c262ca8578a17b07d485e5513a872544ab83c6a72e0b0fb421a5083a25a420aa5bc5eb296d3ade3b28eb6a9df17aca7756fbadf620927dac0c7026a3ed2b0fc8191042587c85756cdad9a209ab70c57f2dc15b2e6c19694a83b207c0e4941cae07160cb81563bac7620529a7c46b269e5b2ab81c49729b14b062bf92c0ae03366c8ce83f50a8d5bfe9a08f8f2c055bf6210841f1e59491627b9244adf7118c412871f0d8e4202b7cc817009a205c06783091bd5531601b94c4a3d33f348f453e3902a1d9424b858327c55bde41383371dc95736ae68826adeb06fc818506b837a41aa753cea710493b761cd8edca3ff365c78591feade72ed41318bb6a52313342629452ac8b207c71d83092c8a4a4276ecedd103942f699a81e12179424e1159092ade351a4b5b56ef8ef21d6ca2e501fa03e22ac81556ed88b212dab75c5eb0ec637b2667c4a51a993dee7bd9035199e448ab74c1c120615b9e9d88826a7bf4f249ef5677acee2eda753c77d29d13f1ea438fc71d4d5b963d687c927095b8e24f877d0e995b861f394acadbf1dc422c929eadbb46046cd4f7d8ed63df2b50c81702725a82b1dc3a5204139e628086df1cf139ee73d963aadb30e6c9da56db904e1b6c9dc50bda9fe20726ebc5f51bad3f6e1548fda9a7b20642be8d3cadaf356c6b085309f9329345258a9d153e34dc2ad8fc8a5ef4bdc41151b58bd6530a6a1c19703193d7e69b8f5ea1270704817556b972a55aca9e56ad81f607bc9154ee39dc65ab4849567986b60d84a614e9788b220743da86cf2b4d50ce1ce9432a47720541d2923a9ebf3f3c753881b1b4a521c6cc4fe983520c047f454bd902a52f48d556678c3e4bbc4105071a33a39648388d9a9e1b3c3440f50019f1e15d41f2862107ee4002a75c6dd29d53df62f5924099f74cd42f58f3b103d4d362be934d19f5328e0168ca29f6b205c7da884f1d55490624b87fd1bd9544e907951319b939f62f985f51cf952ee24b848d1b96512c40b5255891a1b6c3be8754a107420c4124e55829e4cce40c8a712665))) (q (q (ReplayFast.packedGroup 6 0x5062763cec7102d5d4e0f097529a0b3414b85571986b65c62b57d6af104d587eb0f8812a7bf1df49ef4cd999b2209ab70d6e110254bae975881ca6371efc98d4e7d919e39f2b33c6312ccd4bfe97f88229947079465156b3ad66209aa4ed33529395136a2688269e0f3c1c40e524ba496204a6dac28f1b6953ae2f494eaa8173404a054d079a06341a8bdd17b103543d630e90f4a31f13ec8c752c39a164b0aba5c459225a17143e18702aecf122490e96ecad83179c31796c0ac7358e43678822ac7358e4bb3974aac735d9ca3096391472373c540976f26665db4bb38e2b28c258e4a4d8a391b9e2a04bb78a711d2a57e471987b5104538ce719882128c258e440b8a7114f61fe42828a391e061fe42828ed29e072a245488aa71a6e3c0c86a8a2322a24272999d769266657e2769ced32d7e4272719c8171fda207aa4dd7671472373cbb7949b1c6657e2715d7671472373c7158a812ede3b3cbb38e2b1c665184aa64ecfabf229c474a576daece28e46e794612c725dbcbb6976714723b3c4d2881724ca26e4a64576da93643b47198e369d9f5d9c51c8dcf102e5dac59e8ecf09fa1414544976d156637bcaa397631c561624b3c810501d23a2428c8a71153e29fcb884ecfaece205c7678815032603a48fd87f92c2e56a49d88822acf3373c27e97631512206c9468a71032629fc5118a9525be2aac5208d372a85585e51c8dcf1c562a04bb78a872ed25184b0b90ecad671fe4b5951fb9472373c7158a812ede2acc6f7954714e23a52767cecf2ece125cba5cab31472373c4dc974b1c3e37bcb1c9547150229c474a4ecfaece28e46e78ecf156626e470f96392ede2a046f7954714e23a52767d76b167a5d9c40b81ab1d9e1b3c41153438c6e4d0a767c7f9102e4fcc76791fb103e4f2499a829f009a3b84b99817f2b755cc60c99730aecf5d9c3678822aecf5d9cbb58b3d104659e490092e7198a54e4ba18103035649e40c28a23278e3dcc91d8e28ae875cbcbb392e7198a5d0c559976b167a59e490092df1446064c07b974b1de237bcaa397652ed154e6ba18ab32ede2a046f7954714e23a52662d67910461ed428287fb1da65d9cb3c89b91c3e437c6ea976b167a480440d8a892eda331407b81032e5e54e2662c1a72cf21fecbb3850525ce208c3da8cc50ff61414bb58b3d03264392662c18d029e4272a9cd5391502528466295f8a5cf5dac59e97672cf2480441187b50c620d541af92e725b64eb4941881b15122acc0d3929514e2288c96f8dd52e9629fca308def152a3dcc9639546acf3208c3da97672ed62cf4144848d103e56d477081e128f659e41b086390bd234faa3cd5471bdd439653890e51372387c86f8dd514fe43ac7f58a231ee63a548768e371c663c0ca9c9479082645342658eaea40312349f9c76b27e534fe2f78d3ea7e71fdc2f5874eaecf5d9c9f989b91c3d5d9ebb38ab3144a4b7c6ea976f150237bcaa38a711d295d8e54094a0aecf5d9c51292df1baa5d8c543881b28c24fcc90093332bf15d9e2828815032600dcbb58b3d103e509ca7397672d6a3f6c411940901ee0bc4a4081e3299a3fe47fb882123e238ec14893269fb75dac59e8fdb2d69502624f91b49fb7207cbb3835b093e46d441156b5903e5d9cada828903c20a7c13a86392d693c8e70f90dea9372a0453e8fc2aed75dac96f8dd528c23dccbb78a8121de29c474a5767ac3a1fec770576990362a1c7e797109f8f02ac036809a9a6f34dc65794391f8d5dae40f81e1144a518486f8dd521c65dac40f976928c2437c6ea8a2303262894bb380e9293640441788fed10423c8c7ed8a23144a207cbb4949b1fda2084a3090df1baa438cbb387f9281238fcb1c8a23144a3c8c808969b10365204bb888189c7f2a04875909121dd5026a048e3f06b618e411f973529aa4be27edc82706aa502424b8fdb1f4a1ff44128f311046367c0ac91211e52206c54397630a1a43bcb2592010efa58e2bb5d72f150243ac8778a711d295db687190eb14e229fabb7d0e3150243aa97cd2af1035526ebb4946121be3754a4d92f910325dbc51180e903265da4946976d0ff25b9c41152f990362a1cbb190ef24024be4b1c976b10315dc651180e903264a343fc96e71045526ea3090df1baa438ca4d97692ede1fe45128497144603a440f946121be3754871819325f258e4bb89151103229c42be928d14fe43ac877941305121fe401b881f2abe013414f94871e0a2094a0b94c72059504e5558a95151256bca0992d5134a5d22a4dca8121d643bc5388e94a827504ca4d57739d5a4abaa09c7f90faa504abb8d46121be375440d8a872ec643bcbb88fcf10315dc65558a9514e229fabb7d46121be3754413976d10362a1cbb190ef14e229fc54a8aab1f9e2062900ca81152a4802bb6d15114455dae71c89a52e9326e49328dbcaed3518486f8dd521c62acc71390eb14e229faba5d0e32eca43aabb3d76728c2437abb3cc9f03ca5d9c6518a3721de5d2c520946125f22a045388e94aecf5d2c87181e5193e43ac54097672ed25d9cba590e321d62a048dc972f2e915da640a8ca32e5d5d9ea3090deae9737546e792df2e9628dabb2ca7114fd5d8e543881b21c643a48758fcf14e629fa7bec1e103ea3df440e5079a7761d62b36cfed2cd932f665e8d98a60b20641f69304ac1f) (ReplayFast.packedGroup 6 0x5754a928e1328de574c5d68bc12746383cacd565190464104410857f2ca22052709ca891522384c71b5315904215fcb285041903a207cb6b81e11bf95b5e41196d720824c52929c7b524a5389619982a11c494c5620988210f86186c353961527ba5c1498a5041903a453440f4ca5819a410a6c4cd8919495b5eb6b82412082132478981af1046206cb6b87fd01d2207cb5a88252cc620740a78db5031a063c14081e104f20a7414b8f4726a54106b6b9041228a1ff44118d5d099215fc40a84970eca116475b8d2b1bba364c6b390b0adaf206c2098823099206bc2bf8f1310420fb43e1861b0d4e4f74a52881f2e0a4c5433296d708ae4f8c29896b51aca355c41286c728a6364cb8a50418482132440e881f10361ff441181af1e264104b5a88252cc64284196832b050207842b280e9082615fc0a78f29214609e40c78335052e4d4a820d67b0ffa15fc40a84970eca11640a78d2b271e37748208e451eba45741f08d612e2e366a820d0a120820ca2945d2cd230d57d6afa928a9a6f46fc69b8deeadc32a24b70881a9d132d1474453d7a7ae41daaf0c1e129d953766d08e869abb0d4c0818d5d10422074140881f03c65cfa6aec823103a357440f96cf1fda0adca6e88149abb20740d78f1308261a9c40f97052d9e3fb415a88150c361f0c1f6857f2d5a38548068d5d2bc2535c72c85c3291d34fea928d3eab2b5494aca4fdbaca22082b6bc8211cae0fb43e196d69caf57244104f4786620cac7a34d299a52395ab5ac0d3061237aa7b6d4571ed9381640a84591d1556363f6958caa1f1f0c36384590eca14c42a6950e9c1734547054e89a6663a22b70ca71232a5b8295cc8272572586a7f9c62d2c3539b67368ff29c2729c49b756e19bde34dc8df563b902a1164b1d55e390461f0c3148dc91e82578aa82c6a7082615fca828f36ae0b34a46939704a68f4d1cb704ee788b23b9a705cd271c1541ce69490729c1338247098e049d5f4d0489a4f6d9e42407a72bcd271cad336641386c919b1382e7058e049e03342c6878d131e9135464108d511e0133fe67f8d011ed958d651b88172936434cb1a54df903229c427e8a7b29bd453612082812bad32f66668cbca6d34da4600550581625c1a945d5d32516541269fca911bdd4b1e1d1925aa52b186c7764cd3903601d466950d7a1ae20829d6d469276939c6252874ead8715fcb6153fb84f60a0c9fd883105f639c2b6ed76914e63a52786c81f03ea3c32b9bc8152e6e5b72bb7cb452edd5c162bf9704a1cb51cc9f752c1a582206289acd972656173c89a55ed8d5652b4925839b26560f84af64cd399a64db27d3ce85084a3e9a6a1c3491a855d961ab97629a8b41d46a293449c53204c9a383e720e9488640a857d24413dce0ac92c8ae8749f41408f26aa732d1c7c25093a1262072662cfed23722052b07d60f10254b9e94c936f26ba54faba2cf3d2e8944ae8958826a403062c4338186a03b0c24026829f2039547635a951cad2342549a2969121354ec660c872918355086a10881d1fa2207a6e0cdc1103d4abe4138635255d585eb3c9500a3f75184b978a24a93728dca4d4e89aa0a59e65a88b58a6170a7c985540d99463652965c81910420fb43db83a107364b2aa81d3c70afa060ab1ad52524de3f12a2cd283029e516440c563da12a58f4b1a4ca788b2208ab1dc8150ee258ea97ac4891b964bd2654c81f1952329c8f9941ca99f1c1ca675101a66a0784880548b8752522aa30d4612a86540ca069724aec706ac0c04deb9bd6205a6f7ca71103246fc9308fcf15124dbaa64cf3d0f6a3d1aaa6c331066a4a4a767d0ab22ba543e6cd912d2a1d3d361ad956cad4b0a7c40f88172d323c32ab6d56d10314da69b490cb17793a0e40b804d0356336abaed543242a387aab6d25506ae124c24c86db06c24fce75696cc9d731a8434e5255903e0a7c40c83610ed61b6c3a785ef1d92495440d8eb924ae0d5ca51525586c21b6c3b59255102e4fcc764874f266a17bcab688210fa25d7440983a5103e5afc40c94250b1206941ab94a31a0e3a0c22696a4aebb0a1413a975d0c72513440c56a59b8a12dc07496a4aadb0d843b58ec90db61d3c2f7875510320d5c36d8361284a55b47a692b90e123a0ab5fd3c906061d52824c82505fa41228eec77123b941b641087c320d950cea19881ca63b205c0d5931c9edb4b642c18f6ca0fb41f440a4fe79fce487286ad0cf294140de0d1816900ea40da769c58924753c0eb92936e9c6717143519064a4cf20641f687c324cd57e65488ed89c3f387caa19503281a5752a4dcf231482540cb978a252ba951b6a3688209c570e747a0546d8b8a1f0ca3690aea8f338b486790eb2ed251e2bb6ce2d219e43aca509478a5ef4bdc40e4dbd9e4636f2a82cb752a0953065ba94c0aa032dd4a8050f196e653029e6d3cd21e14cce9e68b5ea5bb4b74878576fa5ba2d7a71bcaa91c6d498655492609b9f373c53f570b9b9e2a02871cdcf21c537566ea8a7ea19f37545404e2d9baa438a94cd2991c593f1694c8a7ca8c351847e250dfa8c2437a70fce1f1f893f561428fd4ae971dc4ba556ff89ee5bfaa77c7fd29dd4d3627b934ca4a3494440b4f559eaa204ab9fc3572e7d529ea5388189c3338648675651aca22062821c77d208538467088820a5fb07d497e54198c4e)) (q (ReplayFast.packedGroup 6 0x329c696881b199e1f6cb7d960aa0e720946fe87632e3e0904666857f1e263dbc8cc972d20e655bc702857f01d21d8c120814f034a413ca58818f29920cd419893faaadf206c3ed956e9eb313042668ecb1eb159ee1208dfd104a333470287630d8e5c7cb3d840f29ea5cb499a81e11a5a329c40d8ccf25825bec6cd4ca78362329ab3dc6c70ec65c7c2bf8f6f2e5a41cca58967b1cc255be8c5956ea9635c7ca5883e722b1388e2528578abdb15cc2b68dec996b1fe4b7353039f1e15e2b24d64927bd4ce66d091f2ac072084b0184f70a0a140440d8827104620946fe9339082615fc7898e052e521b1c076930329de4f2465a81a52bd94ce63fe86c726725baab01cdfd104a3334b018822a607179c3179302ac073aacb0186c72673347c89a4d2d9a5a5382ad5cd0b1a1e4562827c14f209d37f66fe8821104a56ac9838826ab5756ac281840b1bfa208499c8e8d287e207aad5c3572b5534fe5448d3ea26f44dc20792d926fa368414f8e23102944de1f6857f2c1a093412591371a2a522ca6e8d96a26f0784ada829f2a5241daad5c81d2b5637f441083ed226e20942bf881f03c256d414f952928e6542c41187c31cae3c9ca2a8e02ab5756ac127881f1bfa44dc40e8825104620843e1857f07da56d4694829f03c2564c75f97431b72395c2de8d152eb556ae40e881f03c244dca764dfd903a20946fe95ab104e141440f88270ff20a040f0829f2d1a09147a155aba26e2074ad5881e9bfb2094666857f1bfa209c28287f90af2347ca5150338ada15cc3a64dfd903a44dc40f81e106ae37f289bd137268240cc4109137103e13dc6668eab2c0638e4b8193bb1a3e349cb835033a066209c40e881f05020784b9f5137a26e206c819882729f640cc4138357199a3aac40f91371a3e40cc4138413265642242819739230d422668f881d103e130424b881501de0a040f088251e26365c9dd8f091b4642248ab9031045608c40f0881b034a053c6da8fb5209e48ac6cc818f2eae5534adb54fb90420fb42608d1f082615fc24b88151a4e4544a7d4d279a4e382289bc57f082640cc41391371a2a206c411948f103a40cca23881ea91f20841f694fb22a24ba2a23c281104e0784b9f57078ffa104c2bf83ed26965c1ca7d90bf01624d9289bc81b0ffa33342099033104e0d5c40f857f104a208c2bc85010a0644dca31881d2656511c26694e9229a20841f686a72e0a1f0c2de8e59291d511e40f8ccd08263c4c40e81e1104615fc2bc85010a06518c89b9447034a209c1ab814f031a5a9489b881d20b24eec9c490890e9a37b4727882122ae4f24a088815050232d408b9052a88f03a4081881527765342819c8252e66208a827c1a503195cce28287fb2cc55b5e7098fcf1db1384ea928e129d57140425296029ef7209c15483532b9957b640f81f506a60c0cb4e9657053e5b1489194e52bd933362b18cccab6f206c6ca95b7019a3dec7555431aac23652a51c4a52945332614f8cc923e53be6a9e94c09993332404f50d79042187c86b55e590461714af24ccd8ad63332b7dc81b0fb636ecb7d83f71df13a766658e9d04da330413894730496208404791872b6e576ca184ccd8aca33329fcd5991c924fe2653d56123e60334411904321793336666882706ae329c26481af02065a9640f81f52d49329e2b48ca7103e5b5c14f8ccd104e13240d78f1301d25a64b99933503e207dc8cd9601209e37b43b18822a09f20941848ef72df2413c7128e5d038e57648198235288e587c4115733903e5b5c0d79699053e3c4c9669365194e03a4666882709925ccc40f829f2d6a2094ae78fe30d8e208ab99c81b0b2a166cb99881b053e3a943ed8dbb1dea20841f697051cb24d1c41085eb0c365414a2f85ff1bd94d1e79d9473011e4d1c8b85733904a0c24b99904ea8eb1d8c7a0874ea86320841f6857f2b323684a2a8e5d2862522ca244ef5853e3a942bf96c522d633049a390731bda366c3ae87670b9a3bd4a3a4ca7adae20546538e8a999b33343fc83572dce208aae7d3c920863acc78280c7197933362b28f13035e1fe440f96d7053e3334ae780e909924c543fc881f053e4c1c410916b1e1a530c4115315904a0c248278eb3266a07d4a6188229deb19bc77a55cfadae3814411503b8a6a40eab6bd6d7104e1fe4b738822ab570a7cad556d786ae207426481af1e26208cb6b95cf262a208c82095cf104234ac9838c532c2a1f0c1f68fcf2dae3574613881d0afe207c7708e0b2a1e3f7c2b38d289fbf0a7c3ed86c70f860fb42cd8595103a15fc78984970eca1164a688fdf2b725784b5f853125ca3eac31185370cb9382e40e881f1dc2268c0f094db179226e42648a39144a382c9eb824d049639747c495b71f613e265d088211f9a2e2c5a8881d103e3f448718f2314825d74b8590eb167a482caea95251f8643bc8798eeb21ee188c9ee8f711f123b64a3795d3175a2f049d18e0f2b354c5641293150afe3f6c40a5315903e0c240f094db1bd6033c77d53d7a9ea4f5a695d61507da15fc40a84971a56543aae7c81d2dae573c0f0881eaca3366c6d5904ea0832e845a884c91472438c4dc8f2314825d74b8590eb167a4354877881d103e3f44879904117163bac4108fcd21ee206cb6b8bc91046357461381af1e26594490596b5104a4c1c6299315144a) (ReplayFast.packedGroup 6 0x1f0c412830908b256d440e91552d7a49ac8ee51d3abae207c412830928d6205422c857d196a206c8e987fd28ba4de4880829f009a4d948e3809d1c3a2074ba9901d049a092c96895baa3a7575c40d9401103e32d48e98623049a347cb174e1d8ffa205424b8cfd0bd651d268fccb51a3e56d440e4d1f8f8620543b2857d08b2125c8d98d1eac5f20542be876508b2125c8d987c32c5e41f465a829f2b6a207467e85c51c3a47746b19361266235e47f7933926b1474e40a857d0eca116424b91b30f8658bc8cc972d0512207467e85c51c3a3d0438193611b063a3c8e955d7996a20841ab9400a20320540f09101103a33f47a05401a8d632d41208285104a207c40a940110360cdcaeb814f1fe644049bb55d78ffa3dbaa00d46b196a0904142881f0612205424b94011b9a1d9483e84f71ede494ca2e829f009a575cb108e2526ca471c40e81f103ee02bc04e8e052c0a500c7de832b065a4dd2a35d46b06a632d2b36c32b1e5d5a1e2e1872b201551aea359687036259b440f969d053e01349868303197a5a647d1566d83ea207a855d1b322ba42ac6cd546ba8d620547f6881ea8d7208465a824128d6207ab43d68706a632d28aac66b07d655a470886232e595a1eb43881f1fda20548aa966d060607d440d963327661f0c14f804d28fa595c40d881f2d0e3fb440a8cc503ea58cc9d9941d2c01595e41287db2cae58f4b67881d1fde4c343b1940523a2114467b907f20460e5c724916d07ca4d62b67ccc52d9e0adc9b153b3904e1f549d956879036208440f947d83ea0a14a3e96c52d0d58ce3fe881f03ea0d74770829f2c6651f440e8cc1223620843e186230b8a1d8c3a387411d2158be688962eaea30ccc0d99750a6cf4d9c9d88daf1ead59f6026881b03622094b3e8e539036034c729567dacfa206c41294bf01a60cdc18480e702a6449aa2ec49f0ffa20543b2907d097e12eca2e95410da21b4c2fa957d2e5552fe4129125282a36528f2c81b036232d419b80d30ffa55049e488150eca534483e8ded228a47947dc909f029e40e47df94be9f7b11640ba817f02f63ef4ba28f8aa6a34de49a8557b83c255eaafcc81b150e3f3cafc543986ae453440f56e9903a0a04b74513d83e207dca184f3790261a9c79b55a590260e84ad255bf87c256fab56c0472d593b3e8d98ecea727204c20984972725578e87190eb14e2373a8a1c81d1046450c41085c50f861a8c3b18f412bc63a4298dc7ef2635524641187c3292244b489e4e639cc638ea907d20f287250ba658c7fd2dd53c663688f18acf359e4a604cb3996632c465592bd1025388e4e48441138d49569b393b110654ae615894b8ac370d5ca764de1a8163782ad2c4412495552ea468b472a9544de7e0910ca5872a7c9618a9c9f8334246859420a59b32ac6568dc0ae0b208472c9704996b209c2828cb49c6738cc40e542fa85e33727c2cb3b286e3e14a605153a2a64b346dd531b8d524c6a897d3a3234b314c8d2535b8ffa16043b0935aadff3a34b9055b18afa140c1f28526a6a34d44ad8500184825d4aac6c81b0fb60fdc8e29690ac7b206c27b83f50a9a58f2736c33106514f1699593c49fe745143678ee49a3f33f47a08e1d87ca5c143338e1ca21720542be8cfd22155c161f286212575594e3e185c5230a1a8c30d9175231a493aa35c1f52c41394672583f51ca1449e7df9126ac9f208c40a84970eca1164b6a964e9bfb37f4a3596532e0a2092b0ec8270fa25102b82c40b081e208c3b194eb2bc95d66a98975920c9594ea358825199a15fcb29881b09ee5c14b0e85791a3e0d5c4138ff31cd95c1640f8dfd28d633344129653103613dc8a986b52e0a1f6c8c58d9b0b7e52242bf958d29d650fc80096ff1d1a15e48978fc10fea4ab423495991a2a4e6489b95a4aca7594c1ad96532c3a51ac4128ccd0afe586c95c9653104a37f492a915110294ae6b29961d28d637f44128ccd0afe576c95c83572ca54ae641392b90a0a388ab0dc8271fe6586c282862b2605495624b925506ae209ab29d46b103e209498388272ca64544666882528d637f478994eb2b7a576c9838827287e558414f8e8d1dd24fe46d08eab23e63a72b29d46b1bfa1ad41f6881522ce594c789829f01623ba29e2d3c51b2d52be355972ca8d72094a3594af2c3a209c3e88cd9104551ae1ab94ae9973541c5ca575d94825d72a57d4af104a208c65c8823295e140c4108825199a51ac41094af2d86208aa35c81b0fb60fdc8c5912f250a37149a0881f08160f846fe88250afe0a7ca358d29233a17344128e050d8e420c0d590429973209c3da87d10c6e1b2465c56c3ad8606c440f829f04820f842818d9f1bfa20942bf8d0b1a1e344c22b871f1e9239148509145252241cc08195971e1a0ad46c25073904a1c7c28183e10afe115c72282411bfa343c685881f1a263d248509145252206c414f840b1e26381483987fd194e573ca5b56c388160f842818dfd104a15fc70287630d8e4544b8f96c31a52548470a505d80ee096482e515390361f6c8a954af904a208ca57881f2cf62084b0195eca95f209c28287b50fa252baaf6c1f5053e3302b3dc825104637f43b1967b0a0251a4af6567b9042090440f88232c0659ec0fa9622acf759ec8a282411bfa20946668e050ec65c7c7ac9073081e53d4b96933503c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207ca129663282942b627091ceaa970d5ca3581ab2a96207c410818102ae05648db554b86ae51ac8cf954b2ebe041441080fd103e42b441188150eca116441093c7264646cc6fa9001103942b68568159236d37d640d87db10461b1c3b284591bea5b041ce919d26fa510c70a83f707be4c02aa5c35728d606ac40f88212a96207c41091a528d606ac40f882126562e845c6946b156626e4791919f1446387c86797692a8e51e45388a7b2bbe4f347758b512bea43ec0c88197278e207c412975110363f3c543881510461d9422c8bff2ebe309c4109265020a03f408081711aa646cc94f8e3d2bb242fc4d2832b26ca4a649ab80ad011a5234b55926d250e470c59d8b9521fe443482a532b8302055c0ac91b6a34b400440e554b9cea42b407e8159236d41565d4910f2399354e08280fd020238f46a955c3974230345d4914f2746525c88393692b85473660688252be6525c88395d71c5e328c7c08c1f1842306460d920d181e0b4c8e6526d9e46288c70f90cf2ed2551c53d95df2bea3034412881b102a116493293c702e24c8c8d9974524da3a142119055134a02ac056954b2a8a5aac5ca91c3175243fcafb91a4a39b30048658e1a9aa72054411876508b24f1c0b8932323665d141ce926d1aa616ec2e09443233a47326a9c8230eca11649bd900b228a1b4c3688f411aa659d499583f71aee357a89bd137221d552e70f8a7b10362a1caef8fcf2532552a8d5c76b235539ee8818e7aaebf2084baf881ea6d330344128c1f1842306460d920d181e0b4c9b44e81904e14147405123a24658dc6cc4e9f9d3e3eba656ccad21955c9e5d09726ab6b440cada53f7a1b24fda79fcdcd1e7d485690a971cab87575cae1557daafa3ecc9dd508d97523f046f34dbd9c3e48546de556b9d122d1487d8b592182440caeb8e2f19463e0460f94972746470c8748bb7175219e4ab5512fa1ee470c860912e9cf7575c60f95c3ab8638ba8a8d10722a13c3e40a8f0f08a639ec8465105a1b24412b16d4972c59570e7c08ca2a34f469c86d5379a1b638baa3bcc012a855c9e87d8ba9218243a488193a32b6b4364a4b93f79d8258b660f94b4a87343049d19351a206525c8a8d0d9183e441671794b59f02436a868d0d1177e52d270dcbbd1c354f3e9e791049dbb4f3c609531fa63e4412aa1d31f1825453e5d78bc2a1f72eb487d50e9975a2f0a716ce2d21d1438e87190e8a1d738b487551b9a1c643aa86ccc5121b1436e62890daabaf314c86c50dd98a64372651cc5321b54d4e9a98816a2ab45544105653aca62072a67d3cb299d5d9e2be9766a597226496553f3a7e6209ab43d6871045494e27e9252adc35b8440c4ee78b123b9aa8ed51d104140760f0901c99ff33fc4095037a06e206a64fcc9f194557d6afa881e9f8b51847e24dd38486374a907d20f2cdd51aea358822a2a7206c3ed9152a8d751ac65a95d72372453caa18edd22a21a9c209935b0c361ff41f6857f09ee333ca449351287258b4b848cb10d861b049fb5151a2a2206a76ed5d7196a4544aa1914f2372206c66794891dba207cada8cb49dbb20743b194691dba5c9aaa1d14f2372575c65a954328ee50e48a8881aa8ef550c99a8cb510420904a3b5439999e4d049dd5543aa86207c8a7946b23721b1ca1c881d0ec639c43a784a726f2570cb60913526563abca31918710360694b7f55c3903e32d441083571edd4de620d841d1e0e4b62a1cccb528722082aa1c81f196a20841b087fd1edd453eaeb8cb522a2453a6decdbd2a8553fe3be849f0ea9573e0d8829f009a573a8a7d14f2372206c6678cb529fe207c9bc95c2a9ff453ca3591b910361b1caeb881f053e0134a7f87fd26a25b8ca6896eb2a821d3c0c981ab103a4f24a08968b1fba5c84b4c8deb03c240f46638cd4a9ff0134a3591b91962575c40d87db09ee1b1c65a95b5103a1d8c2e294ff27921decbac881d21ea206c66787db09ee03bc2538f8f2c7a39241f283f71b765a442a785491ec64bb49d557598e9e1fb4bac96911d1a50fa9bcd3792775570e99a95b5103a17bca348e4907ca570cad9947aaeb320742a785491ec65d62658c6c70eb61ddca98514f996a2084142914f266a5cfc40f514fabae2084a3591b9196a207c0268357196a0904142881b199e13dc3638f6f26ee40043fe90bd103a453c9e4877b19625b0498d84a726223e3c995958d0d823ae2927d185249d46e665a8357103e32d441295d7237232a4b0052419f563bf2a0ac825055e50528e9cfc12a79575ea3588150afa11643b28497103e575c36391d30ffa49049e985f328c63df43e18ece9efb205465a83571efa20841209620a3a732d41ab91d328d6575c363881f102a32d475b8cb50fea33f4ada881c9d6f3adc3bd8cfd2b6a207267ec6c7102a1d9424b857d08b246cc3e1907d29d633f42e2974b23ba518c33583eb1b161c6c2988d691ec646349778e10a3a732d41ab8cb510423dbc40f55d7996a0d5caeb87c3103e2094184946b102a125c3b2857d08b246cc65a91d32d7a5174a0091450da63ee4ad893bb2d0e54548f25401a8d65af43fe95d70c3650043e18815092e1d942be845927a6393c34485f328c63544b2756bd996a575c40f96bd221656d440e56bd996a20543b2857d08b2125c8d9881f2bae5004b5e91d2a217205422c910aad7b) (ReplayFast.packedGroup 6 0x4cd46928d5b1b160a248dd92b30eaa47f425f8d910e5e3dfc6c4540da8d6208c96d967f233e209c40a861f21ce206c0d287b51c824514802876508b2477c934940cacff467c41388230f6a39048a292db213a59fc8cf882710461ed440a84592c861d9494f8d6d266a207c40e8c9f1042142c28494251f3e4eec68d9323251a03f414f8fcaa53f4a7c40a88230eca39048a292db28d649a441280d3034a467c41387b508b240a440f8309213a4a0c27e850b281a0604680863505c64dc4a2692cf23c232ec7df94cf038e4942b3fd19f104e208c3da881508b2590c96d8e41228a16ecb3f85ef284a4272b3fd19f104e208c3da881508b2590c2dd929f28d6069472091450eca4b6c934909d281b4514941850b03020b8c8d7529fa33e209c41187b51c82451496d881b09fa42727ffc29d06a23ffa96dc815233e209c96d929f233e209c3fb83611dc2207a94fce971045591e411937b0b7a591a96dc81f28d6467c41387f706c220944108285233208fc12192d125b64a7ca06967f10394b6e8cf882706c21fdc410881f25de206c9cb87b510453906a3588151c82208c8cf88270d9e1d943da84592052590c96d8e6f10364894b3192830a164a346ba91bb27ea1c14a268d6f274250929fad3f51d2635b47cf5663904e1b3c84e52259c82208c8cf88270f6a4b6ca3583611aea207c3e89667270939be8cf88270d9e1ed4a7b87d31cde48947b3882106c24bbc40f52dba33e209c41187b5102a1164b2192db1ade598c3b286cf1c8251ac825881b23f24a0c2859425251a46ec9d051f99046467c41387b52cc61b3c84e53a19f3e46bc68d9322a097208c8cf88272cc61b3c3da84fd21394b6eb31919f104e208c3da881508b2590c8ab86cf0eca40a4720919f104e1b3c8959283289a4f2ca3587b525b6206c0d2882501a63efc81a81810a12142c94691bb06a20d2c0c8881f061236fc84f8ce123fa412c97e93a104fe4acab31c8252cc6208c8cf8827102a187c74b946b06c21ed47209399103e206c8fc944aacc7598c8cf882710461ed440a84592c8635bca3583611c8235d43b286cf227640a431b8f9f2089598e8cf88270fee2084142946b06c2390441288230f6a20543b29397103e206c8cc944b029a08fcb315045a08a3522727c6cf1c9d58b66139150ab8f43e4a9e90c12b8d4fd61ad836127e9571e8818b9521b2571cb1650c5898e132c862943eadf306acb7c53a18ed651a47a551f9a33e327c18491f8acff0c2406981a5102a1dacb3f91f31b2a4e8491a8dcd091a13847fd5663861220540d280d328963bc494f96632cfe47c49e391f3091a138479f93a0a53f052ca255663a46a5682b20d157104611643da96409c83040c40a919f104e39043db861f104611643b291df2cc6207c94f881d233e209c72087b710461b3c30f94310fa252647705431a33e39049cc881b020203f4a188824acc7209c36787f71cfe54ecb314e41820a040c40a919f104e39043fb8823277b1b3cb7393bd1c9d42fe41386310fee1b6cb6651a7a1822e54881953d21b24b347e08ec12d56469a720d29f103a208408080fd1c86207c14f957aa53f4a7c0828103233e209c3fb91b510454e5e9cb8826ac5b3b049d1962c9d33436c760529f902a1dac08080fd233e209c94f85ef0bd2509440f882308b21b3cb738e9906c25684410529f902a040c08080fd020a467c413929f10463a5ca61882106c2568440f5021a576147481051f9904e4a0c8f891f927094a7e40a876b020203f40828103233e209c41184590f6a1b3c7928e990c022084991929ea863207c6549430a53f0a2440a845929864a7c1b092e30402079c72053838fd64e0ab63c7652d8d503e2469564a42b4854a305045a78e064c8224e75984e3e02b29c16b1cc55d7eba290869eff3dfc3c24e2b90461f0c2e28e2aa3bf208c36891deaad72ed49af956aa6770e749914e2b902a4dec715933aa78b4f14a5e4e6b974257d48e193a31c1e2e547354e7ba92e3c7473d519f86ae467a9c1c6a50b164e0a8cfd46b233e2054baf96531cea595440e4e75a8d6207c0d58e75103e327c07e93629ceb39d4a078180a6db06ac9b2936d217e338ab29c35728d6207c0d596531c664f4c40e946b103e45842f5975f0d46552c8cf88150ed649a441184590f861714a1991770da2498cb159443233a59cab29ce75281e0602719d3d3103a51ac40f91610bd6552c8cf88150ed65d7c4118e332ca545860d591611cea3bbc0c04e338da21cfc40e85c50f861dac35187eb0fe638cc7d0962b255a510cb39540f82ae01340d5829f281e39746649365011a4dda777d40f2b39458608080fd0356567414f8e5d030e09cc0469364a7a70d5ca35881f193e06ac9e9881f193e055c9b153d3830203f49b1554b904a206c729814f282a5912735cbff2b855d7ea35975f06aa46f441081ab1cd605648db881eaebf2084a35919f102a06acbaf882308b21d94aa587f70f6a1b3cb21902922ae494c40d814f27a6458473a8eef1a860d3418b831506320c4c8458df5103e4d949b692f30fa242fc74685090a164f9cb314df590362094069881f1b7e4d9414d904aaa9751acaa5814f2eca552ca3580fd1bea207c41090b902e646da6fac35727a1598e9dd91aea7a742e436787f728d6467c40a8765020a49a496893d30be6)) (q (ReplayFast.packedGroup 6 0x3c3e1ab81ab2eca460c7878814adbb5b7440e882106ae46d478c92f12986205c0829764a36b46d498491e8a9870d5c2518eb0a5e33c6440c96dd0f6a1b3c40d937f0c6a18dc70b8817020a5d92b6ed6dd1026207440c92f12dbe3c64ac256dda5e23c6440e96dd1032204c40e92f12dbe03a4a6156dd902e5b7441286c71fc95b7640c835710420904aec832d06562ffc5c68ab316762a1c86f881b1f9e38b471391fb219e5b74aa392dd1dd629c453d95df1d1257cc5a2881710262074b6f8c271d1e460caa09565035a06849ab8b5117422d64a9e8b951c6a2ea487f91cd2b86443c5e4910d26825234a3a8411229612f44dc8ee725cd5b7eb6f8814a5e33c6497888172d324bc440b88b7104220741208357296e3c641ab882104824bc440c881b102e1284251881d10265d141ab82410ec63a3c0c091311ba24dc4b3a8d9f268213ec1f083f727824fac830900ca96f209436394b725fa53b2b4cc48d2b0a2052a7fd1252ded4bc678c81052ec9530ebb28f199e32207441094c310323c649788822a987208c12094c306ae3a3a978c497102a129c2528ead093e141436787b5261e4bc440d968f10493c664108813103a206478c8813103a2064a7f9699104553fe70288229e33205c78c881b104609043b194ff104a0d5cb7b8e8f1ba13c6624f881d1e32208ab4cc81d0ec65a6465f86c71bda5a640d8804d1026207414f8763197e1b1c80a882104822064a5484a52ba2336caa494e520864cd4b0d4ded9bda3f8c99a95ce99b7204c14f87630d8e40542bf85eb23fe410c1f08cdaa7bf03349ef554983621294409857f295a3a141f0954927be0334ae59692997f5a64409881d10322094184833701a632fcb4c88252952127cba64cbf853e01340d8968f1e3259f47df81f701d632fc75991229e3315fcad7943b1e315a6640e87631042204c12088190afe206c96084f72d32129c25294a910362084409881d04822064a2486c70fb63abc1ab8565035650fca768e8d2c9242f2b4cc29f03564d94b4c835701d23a3ca578ded0e9e1d4441291450da21b4c9e497452cea4b6491f90c52b4a5942a24c81b104a15d44098819103a52a4a24804d053e129c24f84f7258220743b1857f0e863d046cf83e123da3854b4a854b24e25be48f9544990420a7c27b92c1048215fc1ab93651d1e5d14a57923f2b4a4bdab49d1f3102652b41f08d971b463654b499449245a522c92555d188165a64a349042a9ff1b1ca7f5015894e17bc3a75043a9fe205c0d895310e9e410ca5480cd227a0a7c80a5111a222574271ace35229d57ce5d090fa9ec3207435a85c50ec645dc7b09694a26f57dc89b95f29cf7470cafb8e7aaa3b208430f951caad72cec40e8e892ad644bab6cc81d0d6a1b443698d9728d25b6278ccf1925b140a6a57881e9cf743fc73d56a5902e069c08196a4a0433c1c6cb5353849609349689764a3d7390c1408278a3a7145c31b900e9c830a047218274999750fc14f8ccaa8730a64a1c557b9c8655ea91ec8151026207435a8e8f1c0e48f4720548586c21fdca425535abea54d2b35d66b103d4e4e40988150b064e4a915c0e903c2012c9154efb83c2536c77d5679acf2474c8f54e41903a20543b58ed12e6d48f621d923ca4c3045ca244f0f86ae1dac7874e1f9c3e29ec4d18813152246fc93092c31c81336ea7294ac9f270a7cabd56f3976a2edcb798f9304ce336c1869352a8ff5d8ca3f94ec9e1f040407e92691cba3a3a9dcc61f27714fde6ea90eaaa6b2d148e18b59274654f4a9a93f6ab3307d48f4c29f198150e613d8278acf359e4a1c4d75853e3302a1cd0fb287235d48f491c2acb3596470d5289a8d25ae2781ca371e06205a973ca37102e2054512972525cd4fde87c936b21824fdab02c49f0eba1de4b025617ac22585c7e892889cf720946058e7aa5cf4dbc93792e69e0720545118feb1e054fde60093f6a20b55dc86452e79346204c973936eab6b27244e3947b017202ec8e193a32b694b9e8f3929925ce34447b85369a6d62ffc6008edd29764da4882547baaee388cb555369983e3c749b453f79dba4f3e9e793f69e9b1d942468754a9774c7c8838f1d18194d464128c0d1eae4d42720cf71253144de89b96aaa3d743ec5c68d7528722e548e1953d259a5aaaa42cbc9287135d65d090fb1752453ca1c51fba1be47ea8ecc82709fa209c31887d523b149e641387d524f151ae41387d5288156d64128c0d1eae56d2a50d70b2941467e8cf882710461b3c3da946b1aea521484e52798c3e401aa35d46b24f206946ba836123d552d66078ec1184252d296dc1ab2d3149e68cf8827103613f493c96e7104549e6a358d7506c249e26bad19f104e35d43db92db1c82451440a946b273242fc3e8961d0c3e206c941850b0a125b34a4c958b034a5d04a5d87f1030203f40808f4d103e51ec40a876b2b323c3c1ce9020a8f73b8440e4f4dab42207a6bac81f1aea208496d8e41228a20548cf8827217e5b3431c828523323d3440e81e128f535d640f946b233e209c3fb83611c822084142919919ce4bbc96d87d1228a090c9688d7520261ed441152db9c82451440a919f104e51ac41292db103e208c22c87b50eca40a489d964322ae59fc74b861f2a5e477ca2690e71cfe54ec80293cb1b1a206c7cf8d97250606940698fbf281a) (ReplayFast.packedGroup 6 0x204c40e881926ce372407b96dd06b2060c411881b215e063c9e387350e921d1c3a087eb0fe63e0440b943b103e3abc41282a91dca0ccc07b824103ea50e4b364eaf9046204c40e86ab2e3e11ac757839b082245fc9258fd91a8e46747908d8722b2366c82f87b92bb93e066e496dd06b246f29b3cdc910325b741ac881d1026208ca369599103d563e76996df26e34dc440b4fc9a91a3f24ac7522383564b440c0555b903a208c3b187c32d293e1690e8ee6a3ff50ec8ff56d98c365b626e4c81d1b92204c40c8f85102e3b4c4114f859b92206440e881310465b7c08297649b93208cac28dc904823e14412881d0ec65b741ac88192ab6581c8c18e8f0356516c2508825103611ac3be86c727c23a9c3ed9747235a488aaadc81701d25d926e4c81d103251b44094f8590463e145a8881910263724aad8ba12b0a206440e876310261aacb6e86970d3646243f987eb0d262acc59d90df06b229c49fb8e271baa0904aec832b065a2ffc613881b150e5da47e7943b2682551c8ff96d925ba51bc6068b8d23063bac0d581ad034247ec9ab8a7b2ba6577caf98b4516b254f45ca8e35175243fc8e6910f221a52349b3858913724b9a9b3c9a310264d9c88195d71c5e328c7c08c1f292e57dca3d89b92a3d47fe3b191ff094259729b3c81326ce4a7421b915aaab75614aad80f129522e8459d8b511566437cb6e83591026206440f8dc914e23754ad591fb1d2a551ca3793f71c4e4b7453d8bc904825764196881d17fe3e1461395df2c2e0a7c8cc93eb22d6460c13d825b19e655940d68b8d25f63034ab5555bab0a2e8459d8b511566437cb6e83591026206440f8dc914e23754ad591fb1d2a551ca3793f71c4e4b7453d8bc904825764195832d2e8a20743b18f85184e206c54395df1f9e2d14b0b8b59053e4664aad916b2306096c12b9287035a2e345da948d26ae43dca9e8e6b281e26e497355ab81d25d927c2c81701d25d92943cb3b168a2ffc5a88c27250e3e14af990c12b561b1c7f995c3066651445cb55ab97422ffc6138b3b103a5a545c68b951c6a2ea4ae193a31e3a56ac98f95d71c5e328c7c08c1f2a863004888936b221a3f067e08efead2b207435a85c5276a45d4a9794652d2a0e6c6c18cc29b9351b440e534590360fd42a69344abff208435a90d6aa3b20841f6951c9ce31b4c73856ddadba207ab80c7db08d61664b804e7b97fe39ec41150afa78e208485783ed2bfe18946e494431b8d330e2e287c308a2115c6618d9aadbb2064b6e8813103a1ad4aed861f07da208c9d597370afe207441185c510261ad41f691db1eaa3962aedc81d2dba2064b9b95db102615fc80f881d1046204c40c96dd22ce5cdca36824106ae17143e1857f0d6a0fb419b925b1fe6104c30d94650bd64504a798f60a03f209440e88230b8a1f0c40986b507da1d8ca758f550d8e407caf286212bf55cdeb9b881d2dba20644099167102a208cb2a8ed32dbe20946e5974cadb3207435a88230f8617143b191772db2579c9275737ab0a459a92dd5d904b646626a2c81b0faa206427e87b7247b207440c8815053e0d5c40983a50b121ad4683876b247a205c24692331a8a496cb9b946922d65c1291ec357247a4dc66e59764a2cf2064b6e91671036208c27e952aa2cf459c411523d853e06ac9a9923d26c9459e40d916726e20d4cb6e91670c3620742e2881310321f0caf3881b268251b49b88f95048207d440e85c50f861ad434c973f04b61d8c8019173228a493a9b8c8132dba20649b893411f294dc640e85c50bd61d8c7b58413081a4dc4b6c8f0f102d459e40c881d1982459a7cac81d0b8a1f0c40986b507da1d8c7ca96d91e4a46142288e5928d219449da839b1c9133060fa8353102651b414f8cc0a2cf2074b6e881310320d5c8b3946d0482466412d90031d1e37428b3c81b102e459c40988192dba0d5c40e946d0482466412d90032bb2451441294eb1e1e333c96c4e738e3e39ca8b3c8191036205c40e96dd22ce205440986b50b8a3e54b5288130b8a1f0c35a83ed2bb6585472c865129f23922b52c0e92ec93dde5489554a357207440a83a5276e46aa7cac81d10260e847ca924aa2bf20748af8812adbb5b7440c881d10260d4c7bb96a51cda208c40996dd06a6208440c96a51eee07d4120881d1da65ca4a768fe901ee50e4aad92752e662092b94c81d2d4a3ddcb6e81f5104209041a98e672e522092736d4831da6208ab94d72929d949d615492751cda3cbab52cf772d4a5b72736c32b1cd93ddeb6e882110323ddc91d4d459036204c1f3854d1a89457e1d0918922be418a7bbc1f506a647a440d925310453e7e40a8f9f2dbd3b4e7698814a4775b7491d96dd1042208c40d81f504820d4c40c881d10263ddc07b91e92ab650e471c9341230606b4b36882527c251c27bbcf77103548ee40e88131046206440a85892476205c1a98e05237951c670b93feacdb07d412083532bb20aa4b3692729eef205c40e96dd1042208c3b181f504820d4c40c8813237a0a7c0268f7728e2448c2f59189236a2074a3884f70afe5d14960923f24e248a28dac8251bfa1b1c667940b1d5d448eb6e81f5104209041a994ecac77207440a83a50b1258ec7838f9e9d6b204c1f08eb4aaef06ac184957722454bee7ab9545034202d497d56ddadba208a7b8d3b71ee1))) (q (q (ReplayFast.packedGroup 6 0x4f3a657c9b9195e44129f9cfc51521531e41394c7093a12849f951a7971a2d147448b592be6469cb934edb8efa3b6c94456f1904e1ed484e85092de1432ea1090cb2a7a2e548e18ba92746383c9b44f67a6ce209c41186cf26ce209c7b3881d104641ec75a835b1026207441191d525493ad63fb970ea54b4d9c4138f671046494c40d507b903e4d9c7b38813103a208c355907b254a20542c483a51d6a58ea83dc8270c62205c83d87b506c24764b57881b2e9a2092952d367104e3d9c3188813103a208c40b907b0d561ed495288270c621ed49cb52a5903606949529755278e5d3441296c10fa21b24b5390130a1250947859509225a147484356a790261aac1f38d092a1250927b3d367104e208c40e8f6706c20d6cb5396b70bde17a4a1296e6ad4f208c9b388271ece0d6c367881d184e0d84b538bc917fe2acc59d90df1026205c51c81a520f6485486790eb1c4e5b9c284850b09fa51a497f94a12ab649fc9059547171a4f24a6f92dd1dd659a4ab68813103a208c40b907b2d4e5d3440f556d904a302cab68f011e3a2894865881f16a25c94b04946f1bde4844ae34f67ad4e208c40e91d510255a9e4119367104e206c3ea96a706c23d9ab53d367104e208c367881f26ce209c40d84fd0faa208c3da90130c6e5a9c31a863928d62e3484e8d8f268a204c40e8ed32c0e45f4a10946d15662cec7e789a321be2a1c7168e2717922ffc4dc959923d2466499a972d23060a0c13d87630fe2385c97b81a1035a06ac953945b1c4647ecb1a8b511eae30348678fc32bf2577c879946f168a585c7448ebc9b1f204c40e8823102e41ec40d9367104e13f43da86cf213a0d84bb1507b820a03a4b6f55c7aba6571a8ead48323aa372cb6f4ebd96b22e84b3c52a7904e206c27e88232876207496b87b5104a1df423592a71d7a1f4ca7b907b1b1e15342a492ad1a821c6487e946929c14d9e9b396dd0ffa20744118813103251b481493672dba0d6412092431d4e400a921c81d1046204c40c946d048240a49b396dd06b2400c40f881d1046206492188132dba0d640fa8d7528d93a9eafe8823102651b48a28ea706b21fe482e881ea007208c6878d0b0ff2400c79e916f104a5bdc9225243a28a205c40e8813103240a49b396dd248622e43fc83590ade159c40f88230ec651b41208e8f0ea63b5422b829f009a52ac8a9917b2ebe2092921c81f103a208c3b193672dba1fd43f688132052451440b881928da090422b8d0f1a1615fc1ac92430e3e51548b7902b0f725d142dd8dfd2816365c1f094ad28ae32c4788829f26c9490e40c90291046451440e876326ce5b74409946d048215fc1ac88252e8a490c27b94ff10354916922881a9e17204c40e86ab07423c2c8af4d099026342468894b2a053207c81496dd26ce1ff440c881d1982208a814d029048251949b396dd0ff20d64411913d228a1b1c8bc513d903e204c40c96dd26ce5194814913d103a208c3b18e050fea1fb445c87fd06b23db4b6e936728ca40a43fe87f906b241727b6c8251eda205c0d8829f2ac245ac9f58ca50ea53db64118763102615fcab28ecb28d20f847b694aca0bb09046ba919903ee4172a7fc813103220749b388232d1e381289ec81d10461d8c702824111721ff43fc83591d1e1d4c40f94ab84823a3ca55919903ee41744129565102e44f40d88ca4a0bb576482e94fea053204c40e881928da208aa32d465103a208c3b196dd26ce15dc40c881b0ff2204c2bf83591e7a1f0c4108241200657648a288252e3e40a4747915f2582366aa32c8232dba4d9c2bb856b1032206c27b87f50fda204c2bf8359103a51948a2873f28da3e5c120918b20ca52bc40f5465903a20649b396dd0aee519412088230ec6206c409857f06b23a3c960913f22be52bc40f5065903a1d8c409915f1b3648e42e0839b20ca56fc7a054659046204c2bf882107da1ad4a328ff11c2245a474d53679026207440c93672b1e208a9b3d3672dba0d64a415367adba4d9c409951d0f3a208cb51881aaa3b5474b6e874725953c2e75a8f0aa597207c9b396dd0fee4b2ca8e93672dba0d64acc8d45104146268c48d9aa597547440d96dd26ce0d6440c80f703064f1c40f879d0f361e441ac87f70fe25664965551d90322074409951d102a16249db923326e23b429dbd3b726ce5b74a8e87950f3a1e441ac881d1d1e207c120923d10414ede9db8813103a5b741ac86b510420904a57881ea76f4d9cb6e881d2a3a20543b58813074a20642c487950f3a1e6c9db91ab10260f9c9a28e2920ea205c6a7936d103d46ae6cd91ab26e2460297fc81510464bfc2dd8f9ea597207440992d710424b2caff83ed0d6a426495d8d330a923eac3ae9190aa3b4d9cb6e87f717921fc440c881d10264b5c6138ab31676206c7e789a321be2a1c7168e270f2a1e643ce879106b2208c5ff951d0ec609048c18e8f035e06ac0d081ad2d2a462c40b8a3723f62e348be90cf284244fcbb48e230742480c40f9547233252bc96e828304f653847838eeb1a724ab48d68b51212a26e44128c0d28de0fdcb1a8f572ba6385caef95f31dce2d148608a2516b2440c718953d221a2e548888e351b8544fe411881d227e366c2e096caa9c32074411876329c24bda8b9d173249d4d9e9b38819103a204c6e496dd10461d24b6f5367ab0a) (ReplayFast.packedGroup 6 0x38d45d08ba910363f8451293671fa228dc5448c0d134626e49738cd3226e551466e8e0f21a245428d3cbc92af62e840688fbf17fe537c5a894072a8a469caaf91bea46b205451187650b121164a3090d52eda551c91a96f11e9a12347a58f65167a207c5a8940728ce37749dd96ab28de3f4477584bf1792574c51b8ba12be6470cb9296e11bb23b7291ac82726ce20543b296e709fa206c284850b0d9e209440f8817034e078414f974d246a03f493493bb1c81557eaaf96e91fc1449e41386cf2dce13f440d81a725061ed4412936701d2207c80ec81b01a6078414f804d203a0c249a491e1224d495641396e709fa206c412968f103d401e41387d509fa401a9cac82110324d9c0f5835b0502209c40996e72e324efc40a8dcb05b259049ca969ea74b06fc9d24dadadce208a8b2c39922c93f9e26d84df1fcd54ee316953a9b7b36f48fd5351a6a236b492a52a1a54249ea7e4c1e32c515bb626e839f2dd94e3e24c938e9c47209c367861f225557c63e195f0a57f0f9c95f5367a6ce207a657d35f26d54b9e4dc92e7146e289440a89a3102632bc7118fc8a6cf4d9cb6c8ff51032204c40e92d525c251b441152e1829e209c30f814d029647cc94191e925c2208a96ac14f25063e1441156d9adb2206440d88131fea20749b38823273221c496a946cadb33fd440988192db2206a94cd2e701d2013494c56d9903a17ac9a096d8a98f209c36d94c69feb3fd49b3887106c2206494196e710453fd69b38ff5029e3fd497f9393102620644109367103638e496a4ff5a5fe206465a8822a7274e4c9b38ff510424b568cd91e89feb204c40e92ff1fea206496a881b272620849b3814b029a4faa9c9d2ff102620747fa8819102e4e4c96b936701d205dc0a7919b1036208c40b9341103a17ac3fe958127925a8496d804d053e3a0c7598d98a5ff4d9c97f815702b2208486391ef10454a6651289a325324b9c9ae9576a3df2064409936725fe053c40d934123de055c0ac8ff5104220748ff8825233620743b186ab1c7a44946ce8049246e3c1c9cf51ef9032204c9b392ff029e206c410815702b2431c8f7963b104547be40b80e923de4bfc78a882126ce466cb9f828310320a7c026814f10364a0c8e38e8d27fa20943ed8dbb102620747fa882310424d9c97f815702b2431c0a7881b103226e49298817241603a42f586ab009a06ac5c68ab31676437c53893f71c4e3754bb4954725ba3bac51c92151caa3a24af98b451f9e2a1c6138f7126de5234a1b8b9517422ea473d8cad2de54ff640b80e9233601340d593fd1dee49847cc50c7a3e647a27b8c9a310265c948698f7114494bfe413881926ce4a0c40e881310461b3c97f88271032208c3da8ff50d9e20743b18bff10262acc6138b8d26ce4a0c59d89a321be431c5e4915d1ef24cd40fb81f123e2206c5438a711f9e50ec9cb87d52d4637549fb97110c7218d431b8ead268a389caa394af1c2e0e6ca10913f25ba516c41187b50d9e20743b183a52d123c1c8cb545b9372516c7628b512472369471192031dd6289460690c528de387c51b95d3168a4384af996789ef3431c8f48820a5ff205497f858907c23de28aec8271032208c3da881d0ec64d9c40b915d03ee07c48f8881b272e457c0d5804d1992368466b8ead1bd63484a4e515f904e206441187b5218e45740fb936703e247c440d93970c72204c94196a3266a205c367881d0ec646640d5922d2462457c684913ea2bb431c8f48820a18f2064411936725063e12657ca251372268c51b92e7195e431a7facff522ba2084411881310324d9c0a7881b10e25664b1dc81d0d564d04b1d4ff5a2ba4d9c0ab81591fea21c441091e9104620649b3915d029e056440d881d10264d049aa902105523cc44128d9d2d824e7a810d15d26ce053c0ab81591fea208c9aa88191026206c9a0881d10421d8c71ec81d0d5650ec71e8d9d009248dc8104e3d9c7a36546d1939d1ed64e7a9aac81910264d9c8ae814f10364d0441180f702ae05647fa881d102e4d541548f31104a367402596c11b2e35340d590511d8e045c78a873d29dd4d56410915d26ce20640a7881710e2055c0ac8ff501ee207441183030ec6204c355881b26aa3b7c7418f7503560134763813d023604648288e3d1b2a41ac6cc8da71ece538c74086c72e3e46227b3d3fd10493a062098f149ed7455c7b5515d9046457440c936725063e1641387f72dcd45761ad81f523d220828cbc4590b12465c8ae8f84a01f21b491a91f09d6b1b3c75a53fd861207249fe5007904e401c80752d78bd6104c355882725ae14142bf87f90c623a0434e881f104a1b0c3608f672c0a127ca6c85971d3d3d9e96a968f10354d9e9b38f67103232d441152d5902e209c282857f0ff20a7c02692d5104e205c68387d50a0a1fe484e91d3255e3e3c0d591c71fc63a349e48deb1b8a057484d92850a423334a05853320765dca96ad2d50dd21b9c9a18d971f1e502c66685789a0f14143fc88151a0e125c3b58ec925b2378489986372515378628287f9102a341c8999469199a378276ed3a31c1e2ffc76e53ada75a207276ecc011dba4f3ca5d8f1d21b23034a5a55b5974256d2b3ccb8d174259e460c8c1b241a55149408da721953d9e7b38818a00f238480353a5847e4e92882d2d12e994546aae915106c2)) (q (ReplayFast.packedGroup 6 0x2acc9b38825223e41c45388ebf10325614543881f29ce32a48fd8a7b2bbe28dc40b81e1053e204ca948fc9184e186c6ea8822ae2351cc4118dd590423f3486f8a711baa3f3cb88954716a22e2cafa91c327ee43b4a338eeb21ee204c3e1946d24ce4f74ae29213144a545c5ca972517524dbcafb948d1c1e555c88791cc995332a40748f992ec9529e75f8819102620848389367103e447ca53829f03c2536c40b952928e6208cb91c8130afe20841f687c32c2a5464a8d972322d1536ea539071103e447c41293670612013465494db1df6033c07381ab1f323284b898fb6aa3320843e19518a94f208440c8ebf09ee186ca5387c3104547365ff91cca0e30d5c88f4dd7872a0ec46eb4fc985523f227e9c8210f8618947e9530f8c3e1b3c3d987f9261d5bf64108e590f864f74b7e9070a66f204c353881907da4cdc73491691d4534d6a738e5d29d934c66988d349d7f206488f8357103e3afc88f88251ca6447c410881b1d7e053c40f829f26ce07848079483102654a40d388151c0e3ac46e594151045394e40b8ca91ca5403e30d94729ca7206c40b8e53201d419e21e9066aae3392496c95709d7f3afc40f5415902a20843b287c31c013afe88f882510363afc7299415220a2094409911f2cfa4d9c0f0829f10363afc40a8309009a4bd4b0c8819104620841f688150b061d949c787c308b25bb49f28e590a4e5294a31947320d958661ab911e9d7f208cb3e8815102e122414f936703c2204c2c1911f10423afc3b28819271e1f0cb0c8e491c0141b62de906cacfb447c9b3967d223e20949b3922d2e9e1ff414f81e10fda1fd440d968f093e20844098ebf28e620648898822acfb536cb3e5113902615fc41083ed22261f0c7968f270cd219942de92d920ee45a4a8d94f108ae57742b097471ea234546ab90a6ae9f208c14f936703c248b488f882510360cdc4108813103251b43e194e7034e053c75f974f2a46447c412881b245a4d9cb47849f03c258a4409829f10423afc3e183ed0afe104c30d8e6926b652948b493dd2b8a366c22b91131a0a3d449dd8d6b2729548ea768f3b28e6548c126824b1cba0a1c6ff95c1224a4cfca5c93171e66063c96980751ffa04746b88d98ac530aa4b14522d86ae447a9cad32d2a81447e88f8818ac8b3864908511fa23e32d441156e5adca209a88fd11f103d5bb62c496eca23f447c4114e0190420fb46fb8e011cb5403e40b900f2c89447e5ff911f104e4e541b087f726ce07848f488132b2648b4a76863910421eccae293dd1f9a2e2c14391e11036069ca91829f1792239c3f887e91566303441290df2d1e520ca739517103229c4941814d275e47c41f6946d27ee510490493a71742309c0e48ce727de2cf4ba78a250cca389ca3090d52a8e4b7477590f7218242d451b97251a7e49ec8e193a326a2521288fc827272a0d843fb936703c247a44098821223e206285ac309216949ee5a895f4a75f4ebc7e4511f902a1d9441387b307da4e3c2c4845923be509429351e1a3c24e6440c51e1904e4e541b0936710421fdc0f091e8ad0b209c27e9684a72b4e5440c5279904e1edc27e9278a72b208c9ca91e1104e187c88f850b10262054413861f08b239fc3b2927b271f20542c4938ea3c3207c41393950c3e1edc412900710364d9c36791e1223e142c941974d15664b3c0d397192906539cb78834b06a2407414f81e110360a047c9957b04aa034481890391f7e08c41158ced1cc5407680e8fcd1716268c86f88270c3e401c8fd976d223e142c36796f1167a28dca50954725ba3bac5d090f7184e4d9c0f08fd10f6e209440d91e125062f24544881317fe43044dc8b51280e51bc81b95d32a6a56d4b1a90d31eed40de60c8c1b2a8a0b3c81b8fbf25260ae415d9016a03b206c0d380e920394b3e0f08827104a206c8f09283102e0694069830901d24b3c7ff8fb51f7e4a3c9468ce119ca38ec09d8119022e33c40e38cf927b2084aba6c81f104e4e5430f88132e9a4a84ba693671fa2209c9ca861f200e206c0d389b917fe204c3538a890f6e0fb47e68ab3104a268c86f8e7f223e1b3c9cd9459263a5c648f0970f0f9e1f24a418c271e96334c59e826b28221d943ad8761144a57a4a308e211f8a4354bb68a912a8e555496e8b4526665844a0392132a8a43c487c924926ce2094a0381e110362a249ca8fcd156630349758ba11fc2470c53890ff2532440ca4690d92aae3b045cb955321b5492692490690b7a194c9a552a1902a11644138e7f223e1d94246850b25414d2ead1934aa63b209c3678e7cae9b209c9ca861f200e206c412911f0d9e39f4285974d263a5a3c6d191af10294c7640b80d326394e569ca8822a20b441440b574d902e5d34ab092d0a72b206441393950d9e309c4109367171a2acc41290df10265b9c27e850b0a1248d440f8b8d1566437c41393952dce13f489391fb2eda1b3c28592552de22cf451b94a12a8e4b74775881b2506069c3da8c2710423034412936703c20a7ca73934923c2469c41393950d9e1ed4b7384fd10364a0ca41936703c20a7c9a494990f921f3c41291e11fa22e3455990df224e47ecbb6850b24aa5bc459e8a372942551c96e8eeb034e142461388210502204c9dd8f4b28221d943ad876126424bacaf48fe116a251bc53894df2ba646fcaf99213172a) (ReplayFast.packedGroup 6 0x396c2b18f4ea9d31b1ca7456138f86208a682d41926ce207c0f0911f0efa55c4784882110260fb42bf971522d234144114f09a23e204c207840b1e12584aa48c821223e204c41194910f865712ab8c8212832207cb8a95711ae6208aab8d3352832207c410971510260fb42bf8db922d2346c4118d0586ae0a7ca3988212e2a204c1f6911f1d961f0ca8c8d971a0a396aa2ad4552ae153a641087c329d2396a6b9c81310420fb488f8ecb25b235cca8c4ca1861232840679712a63f386c98f94771d814de68609378aca7594c81a5419a23e506485f9367103e45349425419a50a4d9c40f911f2832209c36d95c906c25b341228f92ab934d9c40f92850502564aa0cd367250a453440f54f7a1824e8c74c4ec1abae43ec6518e2f0ffe3b02ac4c11f021e060aa75c8270fa21b6ca759588aa7754ec4135285a23e204c4109285102e53dca0c861b2b921034a0d87db230639dc40f4cb9aa7232e273bc68f287e3a3473b541ba9ee447c85f8357250a204c88f94f72b9242fc40d814f2836205ca14907508325a7c4115075904253dc409861b2832162435383ed20ea0e7c8c955c990262084a7b86a72832186c1f6858922d2464e410911f1026208c8c995c89f2317cc7c8549190461b1ca485419a832209c1ab922aa85b20841f687c31fa650b2915d11f24561b1c411522ba832209c9428817102a03a4409882129ee1a9c1f6911f26ce207c91581ab2b225d8c918881b25063e646d188230f864afc7968e151b8e3e0caac86910d26153c2a48d1922d24b143bd874c9e5b204c41086a707da1f0c7968d7d2ab24cdaa0cd285102e205441094f72832447c1ab90bea833447ca0c881b0db65164074944aa9ef204c41083ed29ee16246658fbb1045332e665882706ae4d9c40f81e1250a205c40d814f28fd332e9b3881f03c24a1440b8821223e1b6c3db861f0fa25264665939929da0c6ca3f4ccb9042187c3db911f0db61f44a4c9367103e078440994f70b124a1440b83ed1036332c14f94ed27de4d94a94866926a65874804958b25064f0c9118da32b120e648b290751a4642cc7885353829e4d4aa7bd285102e4d9c40a881f29ee209c1ab9764a9ef2054410911f0db61edc30f87d1293253dc410861f0f6e447c36d87d12932207c40a9285102e4d9cbb2c1e101d25d940ab8d349d33525c98f8e98aabb5574b165183a23e495c40986a72b4645949be5285a50a447c8c196c71045460e4109285223e4d9c8c192851a6656128c1c82727321b6c3db861f0fa2206cb0e90092b1652640d3928323063f9c9f69593103d3f9e410861f0f6e204c2c4848d07da41a4ae28d7d1c0219943348fe72362542c6cd93db0aa63d42a85d50b102534ce41088130b120fb47dd8822ab0b0d5c9b39585049e3eb414f881eab0b2084ac29715103d5616942881b2b0a204c2c4848d282a208aa85c39f2a1634cc83353db9026162422984a927b6366a942c823250a20848be8827103e5c5440983ed223e1b1c3e18fd3273e11aca1d95a30c364d046db94a5231e199433490471c2e4cf4b2e96ef0fd61bc4a8695dd22d2396a9cfd17d104e2054ac2881aa50b20848be8827103e5c549b38815223e1df440983ed06ae56140f0829f103634d4a7695df0fb611ac6d0815701e24d4cb038183250a0fdc4119519273e347478b8d152cc145f640a917d10421edc88f86db29ee0d849dc54f78f6e1b6c30f94f71036520c941961ca2fb20548be881eae2b4d9c40986a727da0d5cac9517d9042447c9b383572b0a078440d941929da092c8be88229d33436487d8e98a6f3470c88193a321b2525c87d9378a013209c36d87f10f9a4022aeec8232bba5c5482f52c59042208c3e186c71b3652442e192c50cf63d4a875c7c310455aa640a87652d51433e5c68de6a0371efc80d56a9902a4874b548d9a9c1b30747065501974254028c7c821231e3f4c9cf5533a8de574c8e190ff2206575c7178ca321f6525c9d195f717922ea43fe8de7156654ca6ded0df1b7a433c8758fc521de551c96e90a51dd62ed45db935f1d1219e4907514f9752453c9d194972976575c7178ca321f639d47c38caf240d3ffe18381a91ffd485686f921523f53c8ea4d8f232eb939d66108e749c1b308470650dd983e437287dcc1f1ce94cce5a39332abaf309caeb50d9984e4362a80d50121f53bae77590faac23584487b4fc3aa0243da7e2cfc51f855496a928fc2aa0f541ca6054a7aa0e2e5aa9ed53d172d5aeeb5d8812ae0313dcb80501b8fd6406a7e4c3551f9157c6af88818a57f4afc40c4f839f062062a0dc4132835581e2cc9606a7734ee4413514d86ae45326dbc7f31b6d4e0e3b49382a23f4d9c88f94a71d7e453440f4ebf86ae447a6dbc7811b6d406e35687612035529e41188211026529c40a92671d7d577e30d9472a94f208475f881f1032529caef93671026539c88f9071104a0a7c0f08ca92a52205c8d090b7104645f6410861f10260fb49b381e1053e54a43db958509fa539c7cc960722fa396c83486652b8a513c929952b1a6a1fa43f880f122624c1484c8d7b1a621bd43798549238a4cb46d855dfa61e208a8b2d1651025529e9b38825223e207c83894a71f92309ca738ab31d7e2064409882117420a7c0f0958514e22a1ca948ca9102e28dc8fd8a7b2bbe5c444108ba1294e)))) (q (q (q (ReplayFast.packedGroup 6 0x445ca658d969ecb208430d87c3102a11642c48f649f83470c7e08e34a5c70424085835b25c6374c88c4e439c86588282bd05719a259aa90fd21f26e5369e9b091b31b4e534c6df54f794e24322a80cef92a0238d4a7b53bd8fee4ef29b9d1fd1b7f20946df904901964dca9eac82327aa5254991503fa07e42b482b51cf902a55146aa806d09ba409c8e796baaa373a1421196ba9ecb20843538f652a35430e22c88210ee21a8c2e290c3266134ee2cc84f70ffa1d94aba9132a65301249944df390461d943e1845923be15f42fa93bb28c637cc69d85269cbf397c72d4d3d9a7a365a92bc61b0ffa205c2cc84f72266105420b848923ae495c9a6970126fa4eec90d55758ffa105c20a9574a84701ac6f1809d0135423e40b848d09b2423cb699422a52b1dac96392949a6f2a2440d8a37102a288c88f95d51a6d4a5694a88209b6f069c0a788210f86186c8cf88171b6e4e0c24693d12e825b4ca8984df09b648742e194930f9636ca81fc0ad207d539ea738f9aa07f00cc118903ea8572054229942a9ee73e647b99108a1d32e2c7449211171620848e190e9211a3c6a99dce31197148063b5919f102e123441187b52dce116494185090a16480499d925ca187430c40a56c18ee2122c1ce932327a149be4dc949b146e205c67493f3a7e649bc9c0565f8ec6064c363965f2d81567e51b97249bb720743b185eb0f86376ab60c81b233e205c3be86c708d65b043ed81832b3e50f49418eba9ab3208440e85eb102e450ca97900b0942345439b8d589ce71b1c7394ddb903a1a8c2e29172a6cf5234538936e9daf467c40b819301ee42eca1e8ed6a1870e8c86152958d464a52b1fc7c30d461714b1f56c9a592540aacfc4a32b3d4b1e96388149bd3467c40b881b0a9a0fd49a28de92d91447ea4d8a37102e20545118feb2baa4e02b42c7d52d095066a0c835b2832207c88f93671bb6206485f9598a3d7042c8f557198e3e507a9b3cddb26ce453440f50798a1641e26edc819223e20846ed88270f6e187cb8c83612db55c666ed8819223e42fc9b39419103e078c4108ddb104e187c40c87b710263cecb8c927d277e20540818dcb0b12205c7009419223e1cd4b6d53bf904e447c36d93bf2c395c6688f88270fa25064b8c90129bb7204c40c882107da506488f936706aa376c0d58fed10361f6c40f9715269e208c3e19267102a58947e486c72d064e2c2bf901109ee55427f6cddb28320d54410814f103e3fb4a0c936706aa5ab4b1295611e613fb640a8fed2379376e40b8ddb102a123440c88130b12208440f971526ce50640f18355053e577ca0a88229bb7207c9b394191f922084b8a81e3102e0d5440c829f2bbe376c410941906aa4d9c0f1829f2bbe3f2407b971510260fb40a7959122625a5c209916929d2208ab4bc82128320d549b381e3053e577ca73971510265a5c126824b1e3e452489c96311045376e40d8ddb10464f8440988192682385c71c882107da1f0ca1694e92ab2375a6edc82128320d549b381e3053e577ca73971510265a5c126824b1e3e452489c9631104553a688f877d102620841f694e8a027209c88f861f0db6404ab41d419056a0d549b396ad2d0546e690a91b89bdf5c2c8dc5215a42a5c2a791cf232e155656aca8deea19f2e84a9e4e35a38638d47e690ceaa7b54f471a8ba91bb5506640c882326ce207ca0c9571223e453485f5419a23e1b1ca0c95711026104c2bf9367104251b47e983ed1e6e1a9c30d8e690f86207c69790691cb65714a4896152c9e1d6c14f881b1fe2204ca0c857f2ae2406c88f86c70ffa127c99e8fd728c653627f8c817009a06c40f08ff0aae3506488f93672ae2209c98387f90a0a1b6c3e88821204a3e4c40f4ff19042208c3e1881307da15fc9b38ff122d2396c6ff94e5292236a471d941129f955c69b383572ae20a041209199103d55c6ab8881706ae5064409857f223e4d9c41083ed287e13dca8c881f03c20a7cb8a804d28e6454ca44840f1b7245a4b7e8822a9132084b8a8813283252241f6911f199e208aa8cd571102e4d9ca8c954f1bc954669b3882106ae54643118fad053e207aa8cd419104250fc40983ed0afe207cb8a9519081e346ca985519a832204c4109489223e0fb44118ccf999e54646cb543f90420d5c9b3943f0c463eb414f881ea87f4d9ca1f81e1103d50fea1f881b102620841f69571102e50642bf8de51e12207cb8a9531a2d2208c409882107da50642bf911f0d8e1f0ca989033201a57c437a92469bcb447c40f93c9034a0d5c9b38de5053e564ca768f05049a092c10292d127be3a1aa1fd335283220841ab8d1b287e188ca76881ea87f208c409882107da55c440b94190afe50fc2b88dc725b24394a8c4d1b9026103c68d8db921cb5c5440f543f90421f0c99a881307da0d5c2bf911f103e0a7cb8a943f21ca54648b48e8d1cb2518ca2a557186ae4d9cab882810482466440f5571aae24d9c1ab88210c46583440f5571a8322084ab8881f2e2a5c8c411557190420d5c9b3881f03c255c431194ecaae34d9c40f81e12832447c3be95711e12206c0a7881310420fb41ab857f1a0a3674b0981a52e2a53b4026916919fe09341258e5d102a4b44abf8ca129d2208ab09cd05103e506488f877d2ae23c24409882107da127c2bf97151b7245a468a961329e2) (ReplayFast.packedGroup 6 0x13f4b33924d0f6a208a715c81f233e20547158f3b104e56647ad95671ede59544105567902e20543be848d2ace208a7adc8152b3238ac7ad881f03ea3cec41382852e7d3d6eb2a8820ab33207c40e8ee1233e205c71588152b325b1c4115599ab3217cc2fa881d10363cec4138e2b103e20548cf88171eb63cd473c8d3d10453d6e40f8f3b104e20740f082892e7e2082accc81d103e3b848cf88171c561df440a848d2b323d6c4115599902a38ac8cf88170efa56643fe91291045566640d881f1e76209c79a881c9e7738ac40f8815233e205c79d95990ed64b1cb388f6f24f9566640d8f3b1c561f4440f96670db6205440e959910421edc6ef8ee10fee17d47c84ddf903a1b6c8cf88170efa12346ef959910424c1c79a881c9bbf377c7704f35a6523cd49b15599903a0784144973e9e7738ac40f8815233e205c85f8f3b0ed64b1c93e8f3b050a33ec71590bf103e467c40b88151e761df4acc96b8a4fb208486b87b724fa5c14b9d8eda9e7738ac40f90bf1dc22072715c81b103e20548cf8817104a38ac79d876b258e17acae68e2b1e7617ac8cf8817102a1dac963881f2dca3dbc86b927d19f55b967158f3b0bd217bca12881f2cce467c40b88150ed64b1c24696e5270a38ac79d85eb266a47a440f53859042435c3db85fb0d661abc9c297050f9e51a4761844d204d5736413814f1ede20848758e592e0a51a46d0844d24323ea4ae68eed118a17ec75093c72a0632dc77e4f3b903a0a247159335103e3cec40a882308b21d949bd8827103e20747e88e2b1742467c51192df2e5e205c7f58a370bea17cc34886891cce37cc40e881f1c564dec4138289266a5cfa6f9c82117163f343e18f5f0afa37cca318d511a061b4cb23537b903e20741448e2b266a205441186cf0f6a5b549bd8d6d22123cec40d814f0f6a205422c8765103e4cd48cf8817091a17d4a1296c5034e2084ba090aaa21338ac99a881f103a0a244118815233e205c2469109277a3ceab76c81508b21d948cf8817091a5bb2884c7b50d9e20543b2881f2cce38ac8cf8817091a54443a3873b2212142483c4e2b9c56467c40b8815239e1dac963882510364e9419b814f103e208c22c9205104243ac2e292192a5e4a54b82900b1cca3d048aa93192bd54816412881b066e053c77282b11ba646da715d19f102e20548e7876b274a38ac2469205102a1dac40f919f102e208c7bd8eb50b823dbc8aa94bca39f207440f8ee1239e208440a88230eca4e94412881b029e43ac22c91df28ce3f345c5881f103a3f447158ba1233e288c96f972f102e12347f58a370c363d7c2be87fd20fa39c48d9965b2a82137c26d84b926221e0489994631b3a573498b9687243a0fac9558e5e9ebf2d4459e881d2ed65284b928e1325ba42945ff8c0d104a2a245598d3f1d12470c87f92111bce2ea4afb9497220e575c7178ca321f639d460c8c1b240e0b44b438e1b1ebe443c9b39556a8cf38ac40f881d233e205440b848d1046393c3fb8ee0a39f207440f81e105125cfc9d2ce2b181a4e948e78815104e467c40b8b510ed64b1c77f8bc914464b7cb978a3729422e8440f8feb10462ffc65a86cf15665934bb695472e4a2e34a338d3f214a49ec86091c32746525c88390d91c5e436c87d8e751aaa481c966936b1752379c9088ee11675473e9d2881f1dc22072b76cd552dda473a9d2c8271c56467c40b8815091a4ef44114e2b9036207c412919f102e20547158825103620548cf8817274a053c19b82a91cce4a5c67590a91e7a4a529d2c81b102a48049d292831f0a208a9d2c81f274a206a715d109029e0cdc1548f6f10423ea472591e30ed64b1cb828eed2e5a093412592c92a0638aa8f1c82505520cdc0a781f523c60bf47ff919f102e2054246881d1bf65d849c690a9049a092c96488232a06451ca93876508b23ce49c88cf520924c5c10d9324a213207c8cf8817102a209c884876b258e566486b927d2e753dee41184592c85549e0c89526a213207c770881ca52f207c0fa919f102e4a5c142973e9ccf209440d814f103e467c40a8817091a37ec6758e671042093412592c91046540c3b2845923664c2c40e88230eca116496491092592209419b814f055242a479e82fd1ef655e498b80d119be5a1c84f8f689bf720544128dfb03ea44626fdc8210f6e20741548337029e07d48cf8817091a208c6fd876508b21b3c11896432d025a248ab8da7216e540c084810b2592397490f5297902a20843db9294a403209c3fb8823196a069c90053a5904e4e9441087b7103a599c0fa919f102e205424688231bf632d43b28459252e1b3c11893d527965a04b448da7278e4a6a9d2c1f5103a0a2440a88272c824acc41293a52cce467c40b848d104632d43b284590f6a4a5c3678dfb27965a04b4493d51b4e5d5ca818215021247aababc81508b2369c82495032eae47f29eac8230d9e1d9440e8289233e205c24682e505ae4f540c14dfb903a0a248cf8817091a208c3b284592c86455c6fd904d05b2540c9c852a39db254ca842d3c70afa0612a0ac14f1cc94ba68cf8817102a123497484272829396e4108e590d16396c84283eb254559ae2cc9311226558869089500a9ef2acc93294f69ef7209c0a78f7a9ca320842a68e512569386693289b914e23862babd75725914466142973ea22f)) (q (ReplayFast.packedGroup 6 0x3b827c2c81b104e207c40e82891f0a18e441186cf2d093e1641384fd1f0a208a9f4c8270a0a207c40e82891f0a208a6d6cdef0326209c3fb929b250636b27c2cf852331436e18d9562a1b343649088e2f1bce436c5d493e91ce94de68529378a0af0a240f090569bdf20546f7919f102e1364b219259288a209c40f92212336053c961876b24660e74a21941f10461c8ca1d8dcd0b0a162c24691f508be152caf7859f2d8a20843e185c51c924902910cdef233e205cb219221102a12348fa8187035e4b0c3b5923309b249641ce9443288a209c22f854b27a257baa21c82309f6146ca218f4124bd590eb218827103a207c14492c3233e205c40a8def09b2123441187652da650aca8d907d25064cbc3e1914d104141f68cf8817103a207c40a8def09b21234411876520fa4b0cb6981e1051250ac6e68da91a1e344c68596a92e32209484793c920ad590e6f7881f10461ed4b2152c3902a467c40b848d1bde206c9618827029e5cbc91091f525355cbe40d92c3104e053c6f7919f102e2054246972f1bf206bcba093e510455cbe9618827103a207c5d08fd103c2206c41283370512053c40a8def08a6467c40b84d91b52344c6878d0b14464b7cb97848d1fd628dc41187652d524f9483e96d32856540c7238dcd19a238ec816902f05b243ac12e9386a1d720845c590eb1f9a3d7a961c81b233e205c40a8def09b21234961877d212e48848fa92592ce24f44778839d29d6208414292e319f65ae284bd19f1bde2054961881b102e12346fc81af212e053cba093e51045425e961881d217e3b8440f5445873a467c40b848d23ea1dac2298d0f1a16208c8ed86cf0f6a208492f9445050a5094a8d9096a587206c0d3881b2586053c6f7919f102e2054ba093e51045590e40e81e105122054229919f102e13646d48d131a1e342c24688232c861d94b5496d322ae50ac6e68cd12b0d4b0e6f792c323b6207440f8ee1233e205440b848d1bee4ef44114df79036207c0d388151bee1d944114df7903a0a2440a8def08a6467c40b84d91b521234a158df71bba37349e3908519a20b6479552c390420a145c68c0d233e205451192df2e5e28dca508a891036205c6f784d9258636a42468feb1742393c91091f524b22acc77892172eda551cb92806d14e234fc6e08f03279a523499995d31dd6207ca96810b02124804ad0552d96a254b46f38e35175238ac5e49199274609447078bb510464dac906955c9c9f2084142919f102e20546f784d91b52344c6878d0b091a2074b20881f03c2208c3b296a92da650ac72796ba9c57467c40b848d277a208a727cdcd00da561a73ec8270fee1b3c73e8e4e9bdf20546f78e2b103e430cb2a8820a1871dac8cf88170efa123414290c3233e205c85f96c503ea5b1c41150c39ede209c36d973b19f61d4a715c81f103a3b8440a881f1c5637bc40e90c31042467c92b882127325d4c125824d0fb6467c40b8815091a208c36396c70eca11643e18db725923dcc6f495031d99430e770914d217d496640a876b24b137be6f78821233e205c40a90c30ed64b1cb858e2b103e208ca1d845922aa17143e195a7297a402cb828f411b0651a41ce8ee12031430eb85881f1dc22072b85cdef1042467c40b8815091a186cb8590c310455c2e8cf8a37102a288c96f972f2e16205c7f589b92baa54949328b3d1bde20847e68e2b27322e2c8f18c0d174212344118bff24a63d9469d8db7134a2acc5438dbd2cde551c7188e891972470c5d490ff2bee525c88395d71c5e328c73a9659240d37be715881f1bde3dbc9778827272e1ed44114defa33e28dc40a8a2325be5cbcb8588171fd626e4aea95251bde5cfc40f914d167643bc93291e90ed64b1c77f91e3181a38ac7e78ba1091a208c5ff8eb52dbe34ec4d28ab314e259bcaa390c9279a5dbca9c8fc32a0e470c87f8df1233e205c8f188151c56208c69d973f23d22094b60970c9be32a1c6f894a7175257dca4b91072bae38bc65190fb1cea4a74903963f2d62386ab86c8231d6a205422c943b048217ac3b5970d029e45146e897452bb25b547c6869b27895cfe8cf8817102a478c2468827277a208a8f4c81f103a07848f4881f103a0784142973f23c6467c40a8817091a209c9de8822a3c7207c40a919f102e07d48f1876b258e37ecb408821252a0a7ca398fef1dda1f0c4115295a33e205c40a8821252a1f0c41156819bf6207c0fa82852e7d37ee40f8e2b104e599c27e924d0f6a208a8f1c81f103a3b848cf8a37102a288c96f972f2e16478cbb48a87104a207440f8e2b1bf65a044108fcd17163cec1548b3d2ed63f4414481f5181a2e8440b848d1fd6186c4dc932926c6575488f8da102ae0424b6b950324e64b744118bff25d250d485284590f8640fc4d291df236635545a88e191cb643a490890ff1bce440c5d495f7292e4374b9e8ca31c1a481c70d910f2aae53dc27b966aa3c7209440e881f1c5637ecb408821102a3cec15481f5233e205c24691e3029e0cdca0a861b1c96093412592c92a0649cc4119435287611648ef91b32352396cad78db6ad03207c7158f3b051207d4b9f4dfb902a209440e8f3b03ea467c40b848d09fa1f546fd93452d02207414481f52e7d5a0641087b710463dec3b2845924a61b3c8ab85c32d02527c85b9361049a0c6cb644f3b904e) (ReplayFast.packedGroup 6 0x5cb47b7882121b6467c40b88230d8e3b2c3e18e730ec617148aa8fd51c9217bc8b951fb903e5d4c8cc8289103a3dbc41088230ec61f0c5ff8c0d104a2cecb968b8b2b52467c40b90db093e28dc7e6915523f648548dc97691046207cba99199051220747b7915510421f0cb96924d029e476c30f861d11a23ea47798e11243236748e551db9ede208441187c3103e5d4c8cc8289103a49348ed9415228a48648fb84511fa95da640d8a872bfa5da47e784f728764c3c7c2942121de392446886210bde38449d6917516a2345c94e8d9b21e60a7c931826d0a4607d453885791742465485292a2a3b70a2440e88230b8a1d8c36791db29963f52ba9d0db2ea6206c7b788212b52467c40b849f1bde4454b2e57539ede467c40b90db093e49346f781932ea6520475a5753903e5d4c40e4f6fa33e205c86d849f249a207c7b787fd229a3fcc9ff88229fe7207c9268f6f1fe645342f590db0ffa467c40b849f10461d8c958931b17fe303451b881b1c72269490a976923f63f3c54390e309ee37bc9bb81f52336078498496051a765504aba8ee516762d4451287812e122e849e590ef14e2567cb3b95fd268a4654a10926519663b64879953f1f0e51bc9b796112b5a484477c8fc121fe440caeb8e2f194643eca4b953d221a26e48665377903e0a149bb514d903e49348a6881c9fe73fcc92690db103e3dbc3fe919f102e127c97e93ff10454bf640f924d229a20727f9c825103e49347b790db050a467c40b87fd10460cdc0a78ff325fa4ddaad4d19f102e493440f8def21b649dc2cc881b032656a40789363103a39748d1849f2902559485c91b6aacb2084411881d2aca209475a972d22aa45dc77991db21ad3ad641088231d6a58fa86dd24d103e37bc86d815722c649dc72e5163a2c6208ca73946d0ec6373c2e2924d103e436c8cd959110361f0c6f78193233e205c93b829f23465d4c9bb959d1f323fbcaef953722864ed474896272cbe416c25091451b52115c76b8d59104a39349179541279233baa73d24d103e436c0ac8def103a597412594e6a2c7493440f90db02b2055c8db50dbab22206c7e78a871b9e208c3e18bff1f9a436c5d08ab3249a207c6f78193233e28dc40b916321764aa4ab1960721be49346f781932ac6061cac88dcf1046436c40f82851ede599c35185eb0b8a1d8cb2f9537104a576412f90b728465b4286fcb8b2cba17143b1946d134a437c8fd921528f25da4aa3911517925cb48cc915505122cec96e90a5218226e46749265234653b49f9956522e647cc8df8c0d1b3e4704744962b2a7e453c512933aa22b208ca3687630b8a1f0c0c9919f102e186c35185eb222a54dc74291c92c1e589c9d4914308ae117c68a92272015597640f97531039564692695911bdd3bce41187630b8a1f0ca0a9145243244948b984511de558fe411946d0ec61f0c30d963f2cba44544128e85282a3f748a28dda9b9f207c92688211b9e055c0ac91b69b9f467c6f7881f249a2e8486d9591146e20847b788232cce597c4128a711b9e5da440d8fcf150e438c559954721da30342f58bff04820a145c68193102e42ec95481872c0e5764195832d1f3a342c8f3920d0a96117cba981ad034246dc59d93572846378c96e80312b123a345a896ab144a3b8c4dc90a52baa3744a4d93812a653e76410924d0482436c8cf8def103e2e84ac88f6f1046599cb2f88252bb20cb41958193030e4aa47ce90bb102e458c51b8a711b9e5da440d8fcf150e438c559954721da17aca1d8bff050a2e34ba981ad034246dc59d93571b3e508c6f18cf325ba37340189589021a0274aa28b51144a292c4dc966528de5754a4d94af2ba64dbcaca8f071dd652349088d972b4632e48868e3522fe2ea4867910f21fe3bfc98f5667903e49348a6881ca1b749346f7819321b6599c9f8925323b620729f8d24d1bde56449f85667a49a37bc0c990db2cce4934ac88deeaccf206cb338822a4a75d4c40f5667903e599c929919905123e1440e53f19036493440f88211ede494c411524da49a32d4411524d903e209cb33924d103e37bc93b882727e236a40c9942726164a6c88e814b03e2390c41091db03e2207414494c4a49b206c27e924d0f6a208a9f8d3f1196a208a9f8c827103e599c5d093f1233e2acc14f94eb0bd217bc8b5942510421edca8892b4a9d7209c40f881d1dc217d43fb85f3284a5b9c41152b5904e20843db92b5284217bca758c0d1f9a4e645c585eb17922d4446685e9146e205c4118bff0d9e1714ad3964d222e472c51290df23f65c94b82916d29425db490185fd2a8e43cc69f8b3b1d12383a7c2d19f102e50ec7ea53f1a7e2206c41384fd103e599c92687b510454fc69f88cb510454fc64118def27e2467c40b84a3146e3e14ab988212732578c9f48b3b1566389cb988dad1792209c3db881f2cce4ad4a108fcd17163a5cab28b51144a303487991fb2e4a5284aa38ba128de574c5ff8e0fa14a470c9d18e0f26f2525c98994bb1a7e43626d6cf851b5a208aab9c823103e37bc65a8dad27e255cc07895a0a7d33e14411882727d220843db881f0c3e37bc0c98289006e472488a8ee0a7d337bc0c993e9047e090c99f8ef1196a208a9f4d753103d36b64138def233e205c65a97311d693e167c288271b5a4fa431c96b3104536b640f881d1b5a))) (q (q (ReplayFast.packedGroup 4 0xd5c413881f03c20a7c9a4828910422054b2092b3233e28dc4dc8f232936288caea88171fd654942468fd12c722cf4606835b06c232d49de96ed200e2acc5e48e131a6e2d445d092dd28de2ffcb10524da33e205c92690db093e56a48fd824f0482570440d91c92bfa475cab455fda49a47ec8cf881721b65704afe824f104a0904ad491c9103613dc126881f1bde49dc892824b1f323944a10933f1cba4ae451b89b91e46526c8489265181a3f3c54390e310423f345c58ba1093e064c4118bff222a1f0c3b185c528da4c3c7c28bc91dc25cec4d28cfb167649bc6c090ef1db24b7485290c11cb23434901914f1676574c5a8946ea29f470c8a793a31bce525ca5d95d71c5e328c87d8f8719a23734bb38b5114e22894b224e59904239646cd92bb1b5639347d351c9a49a47ec8cf881721b65704afe881b0482208412795a9093e207c6f78193103a0a2401b91c920de560c8eb846b0fb65c041fa8e59256e17347708fc90d0e35fc840506f9f9220926bfcd7f20dd3f266f7881f103a49347e48193051247ec1208821006e472486d95c1103613dc125824d267e467c40b849f104650ec93b93631dc23e6495c87fd2afa38e4aa093c920ad57066f7924d23f6092c12681932b8155a641088232ad2352a8fdd1fb103e5d4c8cc8289103a) (ReplayFast.packedGroup 3 0x4eec7a59411205a206c71d80cb1fee05e4b294f7b9036207440f81e124f259040d38193249a0d5c41387b706c2208c7bd8e232d66455c9418ea90222062a93cc81f2c8249341b0835724f2206c6068ba11372509c9858b51103a3f4459e924d06ae209cb1c836124f2467c51b8a2325be205c40a8feb2e3a5284aea8e1325ba51bc246835b10462ffc73e8cb52a8a2f245598d3724225402b20c8251042207c7e3964110453f1e9268357104e208c36787b5103a0a240c980371f8e0784849829f06a20d2c1b09349196a5b9c9bf949925063d1440d93cb0196374c0d390390316059c0b5933f25265bd2b20c81d249a)) (q (ReplayFast.packedGroup 2 0x59069268357104e590430f9399233e28dc4dc949b2942207c40d930b284e3decb20924d06c20d5c73f881d1fa2078493c80370326209c3db963905122cf4606882506a20d2c1ad881710462ffc367912b2d665514a9d971b25062acc5a8954721e62e84a378fcd1f8e58445c595d3238643fc74c93a31792) (q (ReplayFast.packedGroup 1 0x467e8cf924d06b60d841ab88172c82531c40e90bf104e1b6cb66861f1f262082b20d641249a0d5c1ad8361233e205c41188272d6e5b9c2f785e92849) (ReplayFast.packedGroup 0 0x819283249348cf881ea49b49341ab88272c821b6c31c83612d99)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000000000004000000000000010084000000810000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000000000004000000000000010084000000810000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000000000004000000000000010084000000810000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 52, 59, 86, 91, 100, 158, 206, 215, 235] 0x80000804000000000004000000000000010084000000810000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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

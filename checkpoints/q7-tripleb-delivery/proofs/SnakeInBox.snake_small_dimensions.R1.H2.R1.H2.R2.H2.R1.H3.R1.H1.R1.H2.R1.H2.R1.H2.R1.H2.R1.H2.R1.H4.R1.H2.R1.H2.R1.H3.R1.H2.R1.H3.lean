import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba354668c5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe45c1380)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x102a03) (leaf 0x14968b288)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x133e6027c)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0xff5f73ec)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14c8e8)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xbbd702de)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13a8c4)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xf1ddc256)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1566a5290)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd9dac248)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e675282)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x1776e75cc)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 18 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb2d5e2ba)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11c63126e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xea5cd252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14ee9628c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd259d338)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x140850)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc357f2fc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12be50278)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12e82c)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15deb4294)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb824c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x105175) (leaf 0x144681286)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1b21642b819) (leaf 0x110619268)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1be2844f897) (leaf 0x1857032aa)) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 79 [80, 75, 111] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe75c7250)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14c69128a)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xced96242)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1025fd3f8)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1686c929a)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbfd782ee)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b8c6)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xf5de4258)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x159eac556)) (leaf 0x2023fc7d8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14167b4f4)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613424)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xb6d66234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x139842)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x15269d28e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xd5da4346)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f4dc)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x132834)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc758723e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xfcdf225c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x160eba296)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe25bd24e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x146685508)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1358ba)) (leaf 0x1ba35469855)) (.fork (.fork (leaf 0x1be27c4b88f) (leaf 0x18bf102ae)) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩,⟨⟨(up h 79 [75, 71, 111] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678c7)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x116e2626c)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe65c5250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1458da)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134e6227c)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x130830)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbdd742e6)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x125e44274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf3de0258)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x149862)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142854)) (leaf 0x1de3ac7186b))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10c611266)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x17a2844e88d) (leaf 0x17aeee2a4)) (leaf 0x1b23542c855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 78 [80, 70, 94] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [42, 44, 106, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11e635270)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15069928c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd45a1246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xea1742a845) (leaf 0x106605262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x16f6d729e)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11f80e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278)) (leaf 0x1131e3))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xfb5ef3dc)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15eeb6294)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x145683504)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11161b268)) (leaf 0x3a43c86d0d61a630849052)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac)) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 48 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb0d5a2b2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11a62d26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x129822)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14d69328a)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x1035ff3fc)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb594)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11e80c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xf7de825a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14a864)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12689c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14267d4f8)) (leaf 0x1f63ac658ab))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x10e615428)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb8d6a236)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12263d272)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12b8a6)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd7da8248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1418d2)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1518f2)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x120810)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xfe5f525e)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x161ebc576)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe35bf37c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148689288)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x1be27c4781f) (leaf 0x2b5)) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 79 [71, 111, 15] (by decide)),(start h 2 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13683c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1288a0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x149e8c288)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13466127c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x164ec2582)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbcd722e2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xea19422825) (leaf 0x125643274)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12c828)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1576a7290)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdb5af24a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f677282)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10ae0e41a)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x17a2744d88d) (leaf 0x1528f4)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11a804)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1388c0)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xeb5cf252)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14f69752c)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123816)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x139e6c280)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14f86e)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc4581300)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12ce52278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfadee25c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15e6b5294)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x144e82502)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x110e1a268)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1be2844f88f) (leaf 0x15687c)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 45 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13783e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe7dc8250)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14ce9228a)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x102dfe3fa)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca592)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x128e4a276)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12d8aa)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x15aeae292)) (leaf 0x2023fc778df)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x141e7c4f6)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14426)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb7d68236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12163b272)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x15369f28e)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x124818)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x108e0a264)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x1736df2a0)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc7d8830e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130e5a27a)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12f82e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1616bb574)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe2dbe37a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1448d8)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x113e2026a)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x1be27c4b81f) (leaf 0x18ff1862e)) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(up h 79 [75, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c668cb)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11762744c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe6dc6250)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14be9028a)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xcdd94242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13f84e)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x101dfc260)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x165ec4586)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11d88a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x126e46274)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf4de2258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1596ab292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x140e7a284)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10ce12422)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x17a2744681d) (leaf 0x1538f6)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 3 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb5d64234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11f637270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xed5d3254)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14785e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd55a3246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13ae6e4da)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x107607262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc658523e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13d8ca)) (leaf 0x1d239452865))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfbdf03de)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14b866)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x145e84506)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x111e1c268)) (leaf 0x1b235469855)) (.fork (.fork (leaf 0x17e27c4d88f) (leaf 0x15787e)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩,⟨⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb1d5c2b6)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11b62f26e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe95cb252)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14685c)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x13866927e)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x103e003fe)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x14e8ec)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc2d7e23c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13c848)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf8dea25a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x15d6b3294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdf5b724c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x1348b8)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1558fa)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xb9d6c236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12363f272)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf0dda256)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1488e0)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd8daa248)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13de74282)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xee17c2b847) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x176ee65ca)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc9d8c240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x104169) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xfedf63ea)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe3dc037e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x148e8a288)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b9)) (leaf 0x1f63ac5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩,(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da394668c5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0x10215d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x128820)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x14968b514)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x133e604be)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf825e)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2298)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbc5712e0)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124e42274)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf25dd256)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12589a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ee76282)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x152874)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb355f2bc)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x138840)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xeadce252)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14f69728c)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1408d0)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x16ced229c)) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc3d802fe)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12c651278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x12e8ac)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15deb4566)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x144e82286)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619430)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x17e2844f88f) (leaf 0x185703604)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c728e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x118e2a26c)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14c691520)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcf597242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x102dfe260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x168eca29a)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xc05792f0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128649276)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12d82a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x15a6ad292)) (leaf 0x2023fc7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x141e7c284)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x10de14266)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x11b806)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1398c2)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xee5d53a8)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x152e9e28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xd65a5348)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (leaf 0x1be33c6584f)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)) (leaf 0x620bc1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc758730c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x144858)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11361f26a)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x13e25c4781f) (leaf 0x18c7112ae)) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 79 [75, 71, 15] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11762726c)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe65c5388)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x14b68f28a)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xcd593242)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x1308b0)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x165ec4298)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11d80a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x126645274)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf45e1258)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1498e2)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1428d4)) (leaf 0x1f63bc758ab))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ce12266)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x1ba2f45089d) (leaf 0x153876)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb5563234)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11ee36270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x150e9a28c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd4da2246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11f88e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13d84a)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf025c)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15eeb656a)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe0dba372)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x145e84286)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11161b434)) (leaf 0x1141d3)) (.fork (.fork (leaf 0x1be27c4d897) (leaf 0x188f0a2ac)) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩,⟨⟨(up h 79 [77, 75, 111] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb155b2b4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11ae2e26e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1298a2)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14d693524)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x103e00260)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e86c)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11e88c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xf85e925a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x14a8e4)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdedb624c)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x1b21642b849) (leaf 0x134838)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xb956b236)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x122e3e272)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf05d9256)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x148860)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd85a9248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13d673282)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xee1642b847) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x176ee62a2)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120890)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1626bd296)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe3dc024e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x148689510)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)) (leaf 0x1de3ac578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩,(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c678c7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1368bc)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe5dc4250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x149e8c516)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1346614c0)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x1005f93f0)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1656c3298)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbd5732e4)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x125643484)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12c8a8)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x157ea8290)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdbdb024a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13f6774ec)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x133836)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x17a6ed2a4)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb4561234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11de34270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12a824)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14fe9828c)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x123896)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x105e04406)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14f8ee)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc4d82302)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d653278)) (leaf 0x3c43c8730e41c630851062))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xfb5ef25c)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15e6b5568)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x145683286)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a432)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1be2fc5089f) (leaf 0x1568fc)) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3ac738e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1378be)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14ce92522)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x122894)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x1035ff260)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1696cb29a)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc157b2f4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12964b276)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xf75e725a)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x15b6af292)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12681c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14267d284)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10e615266)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb8569236)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121e3c272)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12b826)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x153ea028e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x124898)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141852)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xc8589310)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13165b27a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12f8ae)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x161ebc296)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe35bf24e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x147e88288)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x17e27c4781f) (leaf 0x2b3)) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 79 [71, 95, 15] (by decide)),(start h 1 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3ac668cb)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x117e2826c)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe6dc638a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9051e)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xce595242)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x1025fd260)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14d86a)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbf57723a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13b846)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf55e3258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x159eac292)) (leaf 0x2023fc7d8df)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14167b284)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10d613266)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6)) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb6565234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11fe38270)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1478de)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd5da4246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b66f280)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10760740c)) (leaf 0x1be344678c7)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x150870)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc6d8623e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f65727a)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfc5f13e0)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14b8e6)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x12789e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x146685286)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x111e1c436)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1be27c4d81f) (leaf 0x1578fe)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb255d2b8)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11be3026e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe9dcc252)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1468dc)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x10616d) (leaf 0x1386694d0)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x131832)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc357f23c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13c8c8)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf95eb25a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15d6b3564)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdf5b736c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x102175) (leaf 0x1438d6)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10fe18268)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x14227c4b88f) (leaf 0x184f022aa)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 79 [80, 75, 71] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba56d236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13a844)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf15db256)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x155ea4290)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd95ab248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13de744e6)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f725e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14c868)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe45c124e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x148e8a512)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054)) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bb)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36be1e887ef079d36b62b487709b571d9424087f908fd36a66498cdc9b4f16e440685b69b0f361c3b54da5829e052466d4da380660e3c3b54da18ece111424a4d9f99ce10b423484289b3b073c0e68cde9b37366c3be80d7018a125a6cdc0c901ba125a6ccc0bb0ecd365e27f8d929b2b16ec40485be9b27172c2e28ce09b2308741654d8f87aa1d826c6c22d1b170bc415f4d858c3236126c4c19b033a336a6c3ccbd0bfa361630e8ce09b070f643b04d818e6a0b1a6bfc2f3057d35f62a886a10ce935ee2f185e519b935e615f8d778332065c66d4cbd8ed617e465e85fc9aeb05ec0be8cde9ae72fd46024d319a6228f26b8cd31147535be6988a389adb34c451b4d6b9a6228d2688cd1112a135a6688894e9acf34444a64d659a22252a6b1cd111291340668089429ac334044a04d5f9a0224fa6aecd011279356e680893a99ff33fc4924d5999fe248a6abccff1241355667f891e9aa733fc48e4d519a4a24526a7cd0d117d353668688bc9a97343445d4d499a1a22e26a3cd191139344e689888c9a8b344c4454d159a2a21fa684cd1510f9347e4378d1f1a1221826a1cd1f10b935063ac80769a7f1d7401d4d3d83f21db269dc5670d1d34e60c98cda9a6f127c21884849a6b1dbc2a786a10ced34ce527856914a134c65188ce9146534be4938437125134b627784f109e613d467085df0bc21dfa695c0b70ecd34a638786989a4f225444b8d05871a1da267fc91919ce246a680c9371272343e2258767010a11343b84d0b924e1eb44944d0792a62554681c099013e1d9423387669a23251467789469a47241448188d70f4e236268ec8ed00be23ba692cd2511fe23b44778d171a4a346c68688ff1a3a22bc45f88cf1a4a343468c88ff1a3a240447288e711ae236446588bd1a4622b268bc7a51185347647788ed114a1e6c4534d259a4a347468688c11a3622cc68b88a31a26224c6888d031a0e342c6878d0119fe300c600882299ff33fc4184d019a0220fa687cd0f1091342e68588569a0f341c4334d039a0621da688cd11110934766868d1b1a32344c68a88d311aa230c45f88af11622294453889f111a21fc68e8d091a0a217c430885b109e31744264d1d90de21a443580611a3934966868d1b1a3223a447588d711b2348446788bf1162348e44e88950f2e225a690c8d911ae1e7c4614d1f9a3e212c671884c9a3f34144274d1d87d21d8a686c8b519da22da68dcd191a2e228268ccd191a3634346848d0510e221cc435885f10c2216c4278c5b1099346e68a88809a33344c4474d179a2e345468888829a2f344c4484d1590f233ac43d4d13910e33944444d119a06343443a4d039a0e340c4324d079a16341c42a4d0b9a1e342c4234d0f9a1e34446008bff1041344667f882e9a1f340441e4d0d9a0634244314d039a0e340c4294d079a16341c4224d0b9a1634345ff8bfd103d343667f882c9a17340441d4d099a0634144284d039a0e340c4214d079a0e34245fe8bfb1039342667f882a9a0f340441c4d059a0621046828d0717f22fdc40c4d0799fe209a682cd011069340e6818d0517f62fe440d4d0599fe20a2681c8371a031d744194cff8eb2209267ec0090fb2002a67dc0090fae002a67cc0090faa002a67bc0090fa6002a67ac0090f96002a679c0090f7a002a678c0050f1e001a677c0050f1a001a676c0050f16001a675c0050f12001a674c0010f0e000a673c0010f0a000a672c0010f06000a671c0010f02000a670c75f0eb61dea66fc75d0eb21de266ec75b0ebe1dda66dc7590eba1dd266cc7550015335e3a9800a99ab1d440054cd38e9e002a668c74b0015333e3a2800a999b1c9c0054ccb8e4a002a664c7230015331e329800a998b19440054cc38af2001a660c577000d32fe2ba8006997b15cc0034cbb8ae2001a65cc56f000d32de2b68006996b15ac0034cb38a7e000a658c53d000532be29d8002995b14e40014cab8a6e000a654c45f000d329e22e8006994b116c0034ca388b2001a650c457000d327e22a8006993b114c0034c9b88a2001a64cc44f000d325e2138002992b10940014c938846000a648c4210005323e20f8002991b0eac0034c8b8752001a644c3a7000d321e1d28006990b0e8c0034c838742001a640c39f000d31fe1bd800298fb0de40014c7b86ee000a63cc375000531de1b8800698eb0dbc0034c7386da001a638c36b000d31be1b4800698db0d9c0034c6b86ca001a634c363000d319e1b0800698cb0d7c0034c638662000a630c32f0005317e196800298bb0cac0014c5b8652000a62cc007064e001262bc007064a001262ac00706460012629c00706420012628c007063e0012627c007063a0012626c00306360002625c00306320002624c003062e0002623c003062a0002622c00306260002621c00306220002620c30d001130fe1858008987b0c1c0044c3b860a002261cc2ff001130de17e8008986b0bec0044c33857a0022618c219001130be0a38004985b04740004c2b82360002614c0890009309e0438004984b01b40004c2380d60002610c0410009307e01f8004983b00c40024c1b805e001260cc01f0001305e002801d000d3056002801b000d304e0028019000d30460028017000d303e00080150005303600080130005302e000801100053026000800f0005301e000800d0005) (q (ReplayFast.packedGroup 6 0x1d92776c4810ec93bae33d876e9dd333ec3a64ee799fa1d5a772c4cb0ed13b8e338876e9dc30b043b94edf88021d8a76ecce506f93b6e20287629db30fec3b14ed788061d8a769c3ff0ec53b5667e830e9d1b339c25e84430851345e3b787051c6a387a75fc025068e1d926abcd571d7e243448789051206348c68b8ebf121a348c4818905121e10343b188ef11e6237474680531185345e3b0806311da23cc46e8e8d1a27230c025876c9d7f3afc68988ef11da345c68988ed1daa3afc7698e8d11be23146a48e791a4e35146848e891a8621643c8885a9dab344c4768ebf0ec2236446e8ed31d19345e46b88dd1a2e3a32769c0471185383e5798e0f15e93b4605187649d9f056c0b08cda9d9b1d8428b838b1b1d3b2e4c484a313153b261138cda9d8f33f41874ec58c5618bc3bf4ec38dd2203c3704e899d1221b2689cd1311ed39fe73f8bc89d8339fc5e34ebf9a2623e2693cd27113139e673c88a89d7b1da41c48eb89d77125c3b34eb98ed213cc2674eb7974a1c4c5d34eb5954205fc5514eb393b613dc4ee4eb18ed213c421884d299331da427884d3193213a2757caf30c3e2bd2756c4ab01b633846788cde9d57285c7498a149d5327a44ed87bb13b93a9e55085cd15453a963b6879d03d53a8e38c82ad0ee13a860a182689c5338a41ad87629d3f1dac0c281f1036539b66c98e6d19c13a7605f87669d37186c30b877e9b17362c3b94e998eda07b410381ea9d2f0acc04882869d2b11a42358cdc9d27045429987629d23039c0728cda9d1f084410987631a3f0e6c1fd4d518ece112470a4d1d98da31d42d04d2183ce187c3b54d0d88ea11dc66e4d1b8ede088c147824a9a33099c3b84d2599c60cca6a6c47108da33726a7c57f0dea16aa67fc76909a61fcc2674d01885e132a688c44109e21392685c6f50cbe3902745ce8b1a1634446808d59126a33fc6a78d4d1a4a346468d8d0d122a240c48b8d211a3a230c4828903112a225c02d83c10ec1347644e88b11a3a230c4828903114a229c02e83dd0ec5347645f88ad117a23444728d1d11f535366a688cb1aa2348c4704d4f9aa2348c6a788e511fa349448b4d0b9a0e257a745c97312e23a2c4b08d0b12c53a2e6ac89311ac235a468acd0712b935666ac8d151a2623f47458d4f11cd34564898d1311ee23b44778911120a1ea44814d139d16238c4708d211d1b352c4634e8b9a9635344664d4b9a963a2c7468d131a2a3a2468f4e8d9a4e226a745ce7911553a26744876310d20d6c4354e8990d238a44354cf3944633cc5124e8794ba33c452f4e8594d6160c5364e839d061d8c597821716593a0e596864f165d3a065cd86fd173939fe3b98bc51c7e2f0a6a3cbe519f62f9a73ecbed19fa2fba6a7cd4d11a2353c73c8d1b115d35366a68e7d1a4e351a73ece791159349e44a8769112e349c6d187609a6729446998771028a293a73dc07d018602fa73cc8a51bd6229a73bc903120a107420b8ce09ceb2a6c5578ab115422a8c54a87c1151939ce3b58187024a06ca738cced19bd39be09c815b023d39b62a685aa9cd738fc1644e6989e613c46c94e6399d205447314e678bae1dfa732c5b70b820d3c72d8ce10ba21dfa72dc5cf1cb5398e093811e9cc313443b44e5f8d5e1a6272ecb7f04ea2e0272dc5d519c1396637b86e69caf0ec419c83329cab0ebc1d88cdc9ca715fc652c6f50dcd36866d08cdc98ef1da463b8ce1193e32942664c9b8ece126464d8c7719c139463b78677100a19e2727ce490a0236c2726c5f70ed5392e264876899371d9c70a8c9b0931392628185071b25391e0c1818119bd39163b3852d08863852721c03719bd34e60c78d389c831b8c3fd86ea9c7f0b5c71a876e9c7b0b143b94e3b8cb6197466e4e3989061d9271bc19f0ed938d639987689c671d8c1ff8c831c6310246704e2f83ee34f4716c3d70ec138ae2c4858b19b938a61ae802d0ecd389e135826d19bd389611c823719b5388e14682930ef9320e3b183ff19060fea710c5f90ed5387e339876e9c3b106420d877e9c371a8c34f869d0d42338420984150efd38665bf86a51701385e316863119c1385624a87669c2709a43d882669b9706246e54e1188921dc2707c6270c463382706c7af0179382e35386ab0efd3826331866119b9381e2c285a29c0b263c4d24e038ec20f841f583d69c030e442734dff8fc210126fec6010ed5376e10e8dda9bf71d9c6db87b11b3137e634988090d2d37de5d78cf7176137d611182c89be72bcc0e88af49be32dfc5c086af0d6233826f7c189058937b623286e69bd700e41ce87629bd32b1456d4cf5967633d459e4ddf979e377a6f3c22d057d37963e282c69bc7088c1604de19b9236fc6ec4cf999f22f626efccf917ad377634f869d0efd376e16a82c89bb31a543b84da9996636a26ebc0e91baa1da26e9c1311ba5375627884ea9ba7155c3b74dd18eca120c64f84809b9337243b24dbf9b7e1d926e7c64f06b236e26e6c3af06f9372e16a82c29b93329c651847e9b8f33846c9857d0a86169a6e2c767056636626e1cb7f04de2e026e0c5a3101a168267ccbd319f22f526dccdb90ec536fe64c8c9b08fd36f622387709b77172438085a49b730fec3f783fc9b5f36bc3b04db781821d9a6dac51f0ed1322e6458ca119c136ce24a87f9092d36c62e385c90efd) (ReplayFast.packedGroup 6 0x376e6ed8772984b30946118f4a9fdf038c0708cda9fdb04a478d4feb80fe3c4a7f4c2330462336a77dcefb0f663b427f3c0c3018e337a7f2c5950b3a387a709ce130ee138d671a82db0edd3f8e3b28021018e3be27f0c1ff0c721daa7efc16302ca336a7eecdb109f2364a7edc5611e713f666598caf1e593f5e5808b031be62b9c7eacac915a53f4e5ae8b749fa32d745b84d27969e2c8c6934fcf95f22c327e6cf7715d13f2e5678ae89f932b3c5714fc7954e2af27e2ce8515213db653e8a909d0f29f454b4cf399e63a1a7b9c9e113e93dd64f089fa9ad73dac4e54d67936e272a6b6c9b713a1354e6a989a49a0f341c4c04f7992ce26027c1cd0712f53e064b3897a9d073a0c7c08f8316a13a0e7418b5e9f033dfc6938f8116493dfe7be8f7f161d3df67bd8f7d15f53dee7bb8f7b15c93dde7bb8f7915a13dde7558f77157d3aae6998eab155134ce7428d3315253a167428d6d1ace35ac5234e859d0a29fa6b6cf711ada3dd45064f719ee23dcc4fb4f719ede3dc44f14f6f9ed63dbc4e64f6b9ed63db44dc4f6b9aa63dac4d34d539ab6354c4c84d5b9a0e356c4be4d079ac6341c4b44ead8952034c7564fc38e4219a273fc2f905c1351e181827c9d030c0416f4d4b8602080a6accd591a9539e66ac88f31cf23a044854d639ab2358c6a388f49bef37dc73f4f879f0e39fa7c5cdf71f153f067c38f8a9f7f2df45c64fbd96f62e327ddcb7d17153ee65bd8b8a9f6f2d5c5b54fb596ae2da27d9cb191a113ec65788b069f5f2bbc5834fad95e22c127d5caef16093ea65628adc9f4f2b1c56d4fa5953a2aca7d1ca9f15653e8654f8ab49f3f35545444d31940234c27ceca031a613e6e4ec89ec9f33275c4f64f9793b227ba7cac9ad13853e4e4d789c49d173a2c4ce4f919d16266a6a5c8f31ac535666ac8d4b1191356646288de9ae72f746b94d5797b635ca6b0cbdd17c135a65ed8be09f1f3e3c4c24d159f1e260a745cf8f1d16261a6b2cd6512d53e3e7c78d151ad235846ab8d5912653e3e6b2896e9f1b35944b64d7397be35ca67ccbd119f139fe5e08e7e9f172efc73f4ec1977a3b027c4cbbb1d8137de5cc8df69f0f2e5c6fb4e89972a3a227c2cb931d11350e5c88d429d073e0c5a64d09965634226a2cb291a8933d65938cf51d062cd267accf516853e0e7c08f8316423a0c5984f8399ea2cfa7c0cb0b1eff2bdc7becae11ef72b347bccabb1eef2a94755ca8f1a673a1453d4d55949a35526aeca4b1ab9357e5248d5e9d0f29146b34e859ad63a147438a431a66294a743ce8714c13a167428a6e9a63284c6984d71942235c26b7ca0f1add33ce5058d6c9ad73dd46b58cf314123aac50c4cf399e6289a7bac9f31ee7277c7b8c9c91edf26d47b6c9a31ed726346a9c9791ab7341c4b24d63921239e2683ce811a0e358c6ad892b120e354a683cd0712ad3a064788d47918a236a6a4c85b1a9139f642c8d489ae735cc73e8d4717d539f673e8bf29ae735cc7408d4717d13a0673e8bf09bef37dc5d68e81174537de6fb8bb69d133a245d58e8117413a266fb8bb49a87350c5d48e81173d350e6fb8bb29a1334247418b389a1333d45a34d459a8a3a0c59b4d4599ea2d12693cd271d062cca693ccf5168135566aa8d271a66296a693ce8714d135567428a769abb35746aa8d3314b135567438a669abb3a1453a4d5f9abe35746998a569abb3a1c5324d5f9d0a29ca6b3cd671abe34cc52a4d5f9d0e298a6b3ce8514e134c66988d671d5628826b3ccf3145d35c66b88d671d56287a6b3ccf3145935be6b78d671d5628726b3ccf3145535b66b68d671d56286a6b3ccf3145135966b28d671aae24bc6af4d659a0e256a73cce791aca35746aa892c9cf3341c4ac4d499a9239e46938d451a12350c7444f6988721da2733c3431d7e1d8272dc64f042e1d8a732c4ef09e613d42788e650aba33841a785bb1cb6399a72bce951c5633741aa8e569af31dcc1778d789cbf1dc42ae8e5e9d431dc41778ea09cdf33a47374f6799ce0884038806e9beb1dcc16a8df49ecb1dcc0c482d50591372e6e587729c37338c72b4e1d8d3a1a7c70e8e1a9ec733a4093821f023d3d86673809b010201ba6e6cce51b99373e6e787629baf037c6eb4d29827e1dc40a08d289a6f34dc3b24d8d9b1a1dca7afc4a901a62414481840f081a3ab403387609ebb071c3df81c89eb7072c3cc81c49eb31d841e987e51b053d5e3b484d30fce13427aaccef04da01f4061807301153d4e29a8cfd0e3a19343ab4f51858e1dca7a7c2c90ee53d3616387729e970afc3b94f4985921dca7a3c2650ee13d1626787689e8713343b44f4189a61da279fc49b0ecd3cf624387649e7706bc3b54f3999d2150267bccf70e513cde33a876e9e6b1a443b84f338d321dc2798c6930ee13cbe678857a9e5b1a3c3b84f2b8d2e1dc267dccfb06113ca60f5876c9e4f0f443b04f25879e1d82791c3d30ec13c8667683ac9e3f17fc3b54f1d8bf61daa69fcdeb1a7d3c6e674811e9e3317f43b54f1799d60dca78ac24b0edd3c4e673806e9e2306cc3b54f0f83621daa786ccef08c13c2e05e87669e1309443b74f07849e1dba782c24d0edd3c0e13487709e0302e43b34eff81561d9277ec0a50ec93bee05087649df3029c3b24ef781521d9277acce708513bce33b876e9de319e43b74eef88fe))) (q (q (ReplayFast.packedGroup 6 0x403a8a0c76505323b4401180271b5d44fe37786f30efd44f63b18c53069a38ca89dc5090a0a338289cc769096244de2798cfea26b1dc46708ff90aba37626d6c1451b59427e2b1909e9e333c744008f18a2670d6438b85b6a26307540ee877c9b47368c3b4512f82a2055c66d512d920a10344814d139186344c1da8760a1671dac5658df3216544ae0878100a2532e1c5c48e1916de2dca893c51f1dd944965bf910b1701448e6a490691ab638146a98ecb12ed448675a8a9514f22a0288eccf91f12377c88e509189c61ffc2704d238a5612fc6914e7d896e1da2666c4f307221392664ccc9199a3caa745c6a504e61dc288dc6f50dd53afe2a58e1e9f2341a47c88ebf12ea34bc88d8e8a9d7f34547454d2fa1562582875cb49201a2d2a834c92720d2249c49490eb1a5e1da2875c0750ec941a63b78f6912513ade75b8771174e41a48754d499a923afc3b083451cf9423e84790910ed53f8658f8b1d1fc2447e31f8760a23b2f8c6b9511b9aca3e3a819d0330ed5446604b911785520a1a88acecb12c5444e3b8814305523d1a888c76b0712443e3188e4ca21b1dcc1778ddaa2171aec35c8ce0a2130ae415586e4a20f37ac1cd81c4a20b150c2ac8f389e1f24140318902a19f433c7954e8d99ba10bc6a6876919ba38ec7464ed9828608240e54d9f99ba38242238d9e98b71d0c7a44c5d98ba316c76c4d059a0a0e2c7874c718ec210246388e2ca2071d84204833f206a44063f18f22a0a70e4482950ff872e412281ad0350ec143f63b1840707223b6a87dc76b0aaa0e2c7104dfd8fca37f287cccc119763c7287bd0e90fc6400287ac76319c20d3c7194cb58ece1c541ac8d4d196939863b1840707223b7a846c2091cb6364c8469008a00f1dbc3b48c5118aa10cc8038ca91cc143ce1558286a1e316a42d583450dfa3b426e6c3971b9943be3b0851f068236ba876c2090e2a422a875c7150ecd40063b484f1200143a63b484f108663982873c5670d3536ae3b28705086a36aa872c6fd0b49438e3b0840b0a3a360a870c51d0a4636c286fc76506821bec74a8dd0a1bb04a486b50db8e2a0d642db50d98b4a32ec2d14d378eca119469b4ca19dca32847a250d782763c6a86ac76f02561bd470f50d398ea31c479250d18ec60e6c6dc4db39b661d9a867ccb91e59433617282cd0595432e1048ea4a0eb364c83a8ce0a0e32b0456c8aeb20e13cf66c98ce10a9e16aa69bc765093e10c469b87df1e79432624f8ce0a18f2de47df9067218b2e1c5c48dc316da2dca861c5451e7143061cb8d4ca17f2dcc5c150bd931203444c550bb93b613f44ee50b99326265485bcecb12ee3e0285ac2d919f542ce56990b195ce2bf273cc7691e861fc47a24e019b2639a47004d23872e13826accd591a4639e275fce7d1d7e3522857c989095a262a856cb7f0d762e02855c9890196262a854caf303c22bd271ccc731c71429e5b08b729e7f3cfc3b350a59ad2355a851c9890956262a850c9b31375385e5798e1715e932066438c811e31427e2a38f38a13b0ae43b3509b82be056466d50998b76201c2de5097869e16ea84ac9890952262a849c77116de370c7dc8b77170e419a848ca3f1ba629027f0cb1d1fc22c7a847ca3f0aaa290279fc4490e2235446348f3ea11b396c1068d95069e1d8a838cfb11fae3ecc58a8fb51a8a41c2840c4ef2101420e8418770a117396c10685bb06b21d8a844c4330d463b8a80ac4f12029353e2a98d4ea10f0bbc3a08770a10b2414481806700d2337a841c13f1c25328e6518e60a10313d43bf507f95d62c0283ecb011629326e6298c4f18d6326a83dc13d1e3541e6024876ca0ef364c670855b0b8141d62a785a6a0e73a5437150719f722d54833906f96ca41b65bb8b86a0d7159c38785c09a43348466f5069974a0ae45d350679f823e1467c8f891ad2377c6ab506581be40fc3f68dd6a0c715842a4865b1e7141862798ce0a0bf13cc790505d82261df282dc15f02b23a4282cc3510e2a16f282bc5a51002169a82ac3831db9414e27984e6a0a3364c670854f1a9d413e279839509cd41363b186490ec60e6c1ac8ed8a03f1d8419f85a5203e31d43f18e2ca097153c2ee85a6a0930dfc76e504780921db2822ce1f19463baa821c54719b9410619b8d24a07f10f427884e8a07b32a464e84e8a0771bd481cc553206f168c63885aaa06b0cfc2048e2ca0673614670854d1e3d40c63b786f50caa406a817c763080e0e4c76f502d85223a5a815c76b0aa61cc4710502986821c142d1502785420a1a812c7610c6e0d04811c7610716147c7934dd7887a375a810c44907361cfc2704e358e6a38d43b5501f98ea31c47914c899dca3224730501d8ec2101c1c28d8ea0371dbc7fc90069d473a8c15985b6a03308ec1238f48a02f1dbc7788ff918da31cc7775015888213a2809c7090de21baa667cccf0efd40463b28efd0f563bfa7eecd9309f63f72807c33b1a4937e66fc8770996b16dc2dd8cb5193540363b982350cca1dc2805c761070e101c6c74dd588823752804cce11b2615742e050078ede3bac778854f200b10cc6704cbf9de232fc70f50039cd2364c800c4331e853ffe32b865919b93ff61c884f31ff713ac3fb84e69ff31a847fbc6a319c13fd668287609c1b1d9c7068d989d9308947644ff3824a3c6a7f8c13f1e35) (ReplayFast.packedGroup 6 0x1dbc79b88031de1486e1dd83bd19b9486606480c50ef93b761c08edca42f1dfc27a872b1e894856324921380a21d8a908cb01238a45ba8f9c76d030a08248f9520f92c63de43b28993132a42ac4ba8f80a3e71db40a591f2a41b3284670520b8e820bbc79652098ece353470a52078ece0d648f8520589e613c484652039d26043c273520195fa2bfc7578adf1f9147fe38890c908ca12728fec77108921c4479651fb8ec6149c2058edaa3f306543b651f78aa23c7270dcc471c3545de7159176a3eb07d43be51f383e23ca28f6d1ed0ec147c63b3852d1aa147be02480510ec2450c3b151ed870e101c71651eb97063a22868c7630c92434270dce951c353e5e3d08100a0e71bdc8394f9b9f363e5c4ed89dd13a61eec4e351e99c4a3d2a667d1b105aa3d3a66bccd7199d357e3b188ed1a2635628a5cc7518d63b5a7eecffd1b2a364c7ee844109d21a1c3428da6983b1dbc7838ef71da230747135003a0061da27d9cfb322953426684914a9f6b34247da4d6f9ade357a68acd15132d3ede7c78998a297452c7db51e7a2962d9a6aaccf515f22c4a7bfcd27211e35248348f7e9abb35748478d55151547966ae8a86a29b35745424cf599ea45326a2cb171a8946e602a91b8a3c7014c1da8762a13b1c7c84e51e1a3c21da429281090ec147863b285210ed1477e02983bf0ec546de62891b6a38338ec8e051bf981a46fa8cbcc4b232d461e6249186a2f73b3c66d8ec922f5419673e9064a1bb05640c590dca39718dc8e551dd80ae1db269dcd3b0ee1476e0c8876ca27b314489e509f8afa427a616cc2d185606840e550f7a1ee1da2845c2092115435609490d4a0c716148314d7d9afa1dba87cce3505b9450e2c391429b3f31346cf506782a608bc8334e478ba6391c2ec8eb6a2c309e48b04f199e321daa6feccbb0ed633046fe90f8a3b3087c0c7813f1cc538fe71f8e3ca17342e47bccf8d1ef1475e6ee8e1d0a3a363a86cc6fb21b147562a986f50b45474e324876300a21db28e8c0510ed93a367468768a39f1dcc7128ee0a3970e2c8e551cd867e16a28e5c5530e62180a8e4c5670ee1471e1168770a38b2c546a251c3a01a3b828dbd1b70edd470666e8d4d088612cc8da51bf9fd2435a8dec0571d2146ee3b48d4f0e62400a8dcc05719b546de7fc84331e6d46d62178ef4a2870d4c8a14ee98e5e3ba28d7c73f235e1dc28d9cd9f19b946c6114822b19b546163b491851dc946268c4876ea35f1d0c7a7821d0ee546b619a8d249b3f312462284b31b3d46ae026804f19b546a671d8e40a34f3ecc7da51a59c321dc28d1cd5b1aa638148558974a3432e0c5c28e1916de3f428cfcafd233b45345888cf4a10b3fe43b84c158ec2363c3ed8e2ca19312848644c17982e30544828903210a01943b0912d0ec541f683e8d44a337370c6f88770a3332a842e68aa2a32f38ec2a58f38a32b2a843e08aa29f9f3f3c6934f4d8ee63b843e38f4ca2db1d9c04e916ca32711d433186e09dff1d9477f87931ded4646273918f8fea139271ace350ed1412625a8399209134ee3878d3aa31b1c448c5cd4d0dc1462621a86f71c3d461e6bd9054a30b1ffc7255183938e3acc4e789e4a24f1d941a09126a30301547ef4f0f8ec22364787517f9f0a41be8a5906ea2fb2e1c7c24e7b9cf61d9a758c7690a3e3ac2754c9eb1d52271c4e7517b8272061c7f65179845e3fc28bbc35708c60ce4692517593b644ec4ee517381aa03643be4f699ed210dc3b2516184de09dc3b88cdf0d5e45828b8cb01170e2c545bb8d4522df452c5b2516d856634aa8b5c2710d4a1dc28b4c52b09c1459e28b87689feb145c1c58f269b47368c7fa5165a21633ac66f516399d6076c66f4f4781023d1a8b0cceb19c1457e2b28f38a2bb045c695515b8eca3be47b4c0751ed21dba8accea7155545562d5903722a9455e2a986f50b5640ec8aaccc119c1454e1449026a2a31dcc06f8d7ea0e318dc31f876b030a3ca2875c9891316034c06d8cde9c63101c7184c279da2309c77e4ed38ec63b4c3f48ed69a33343c2248d18a0cf061c09f8ff2985f30bc66f4de38ee60b546f150c78ec20ed46c74f0f9ab2358c78788ec9a2f1dbc2a48d169d6f33bc6704f1d8ed637f478e5129a2523adc86351298ede3adc5bc8fbf2252419a7f0ceb71fc243ac5588ac3155641c2849ceb72125453e75b90669f0f3adc7c34fb39fc23eca693d0eb1fc2349a6a1ceb71a853a0e83490eb1fc235248478e8316e933d67f08cf49f1b41a47c64cf3a11e33ca742d069211e35247428a969abf423c6af4d5da11e35727cfd08f1f3d34568348d149acb41a46b24d079a9241a46834f8fa0d23e3a7bbcd49211e41a47bb8ae29a6741a48478d491a653f166a49069211e3f126b5d0691a9235aa7b7d0691a923dba7bdcd49211e41a47bd4eab9a9241a48478eab15793e0e6a490691f053dc68348d491ee1354e8348d491aa5356e8348d491ab5358e8348d491ac535668348d491ab13dae8348d491ed627427cacf911f293e4e7c88f929f9b41a48478d491f993f0675b8fc09bef3adc6fb4f8b9d6e3e2a744ceb71d113e1675b8f849f6f43ac7db4fb5a1d63ed26a2cfe11a8934267f08b1b1a1145368758b52a29743ac5aa5149876e0ee466e51478c7a3ba26e9c5551ba61daa8a2ced1183a3bda8a1c3b108e2)) (q (ReplayFast.packedGroup 6 0x4b4e8fc8ac0a5a34a7c4d552cfa53e26a2902d1f915854b363b691f50efa081479451178c6e0d14793502b8c6e40aa8edd1df04fe0a043b4838b0ee6476c71b84b10a2e48e488b876d0c6e4b34734857f0eda13cc27885170506488c902877305de03f493b52058ee2481475290c7220643fc71852cd80a21d8a87fc55d20121f842de508787c60f9c2db511784fe0a043b4838b0ee6476c71b84b10a2e48e4141828524463a5c88b87670ee211bc27884f30a52112479f8ce123c6144c07e86d31e96421c86752cb9c12111c79652c38c920d542db51db850209fc8ed92c30ed2145c1c584b12472477c31b876d07164b2c2bf84b10a2e1dcc0c88283244643fc2958d0d0a261d243a392cd09e613c40c892c7211a38c475290c6a59b1dc417780fd24ed4b2e0288762a5931dc419f833b19c2382486752c79cca15743f086450b7a1744840523999fe48e2962c773059a0b947a452c38eda0a14140828304fe445c3b88e970ece11bc91185291aa21dcc0c88e6f0ed2477c258805123721d8c673835321fe3372713c2d5031a326a845d0d31b0a338465d8f1e99373c241298f489b2f1dc439f86550ace3cca727ce4f1b2e36c292ec33f24ba42628cbc7731e921ee47704d879942361a951ccbd2545436e3d18f289bfb0d543248ea2a4df1dc421f86a324dd4ace08191f4a0c313c48304f1380e23c4a8edc28104fe0a0c14291db0dae11bc3b390f3213e1dc28edc28104fe0a0c14291db21e61dc4330909ea3b7476c3b6877303224acc3b38589050209fc1419223221a0bbc7a487691c6a145c1c58ee519423da46fe876d05521d9c2c4856121b601443b14dfd9bfa311c6d68255232e3c1a6fec5291d7a37f46708ceb19360d448458e26a4733d147ab8e352471389e7138e149bfb37f465e908b0c7e3ca264bcf691dc94ace3b68773050239f48ed92b303223d2a86dc64921b5476e3b484b10ee219843b985890ac61da41c5851721861d9c14085291e7e47f4906874123b639aa817c7630766192481790f4986b1dbc3b982cd1e9230d47844eaba53e47e46898d331f8e4ac4755511da55e3e2c88e4e8b9d1633b48854c919922325c70f52c180921db295fc9e71366359a95ed29f1a263e0c7028d2f1aa54aee1a49040a573359c7bacf751add4ade3b2807105323b4295ac2151da94ace1778772a563465454652afa55e1dc45e5874117994abe5e582f717993e4e94f89ab1f253aa64ea8ea8a55b1da42e285cb1b260e149518ca39b1e1f746c14ca99952328a955cd1d18ea203c2d452a9a4ee4a9e177908723f9322e2628ecd1e4e31b464552a588e6024c3b352a39dca322c7a24feb80e23faa950c76b0a9a49fa94fc99f1cfa268294ec77305aa0634770529b80921db294cc77303220bcc93b4de38ee606346f152778ee649dc7a5529796e62bf49325295841a1d8a949d16f16ed4a2662b8c531ff21abc3b7828f251137b637d8deca5231dbc3508eea9a371dbc0978d1aa51f3dcc679528d8ede04bc9464e679cce009c3b2528d85aa3c22945cfc91f9d4a2616a812f04463c22943cd131d961d948758c1723454a1631f8f289e1f344c3b188ed225a356a6b1cd131ac63c3a689c8c31a26014c3b15245937a273c9224def85e637ba941d14d153149fe3b5863724fd4a063b58f291d4a18e43b0927f8716393293ec0450ed949ee2c2858719b949e63b786f51dd549de3e68e3ca4eb12e425d8cdc9ac7358c6ac912d11dd49ce38886550dcd3d1e3b88fe902863d1a7b0cfe91ec149c623a8ef4a4df37644058f2aa04314b4810526d9c5a363c60a802724d7478476851f583de47d27aec0351eb93ade0ed862d1d6d49a65578e7515422a8c9238a810ba645d68ba92679ade27944fc4e479542391c5514f5d83c23d72713cc1f1c4d49968ce8b609a3307043e181c29c4f389c68c5263a1664672930c4490d35483675c920c98433cec6108f1099eb3e3c67a9069211e35247be8b129adf3e3c6b74f7f9f1e3dfa679cf8f19e535c67c78d709f3b3e3c7ce4d319f1e34c2699cf8f1a653f167c78fc49d573e3c7554eb79d6e337a92fc70f0dd549767a28ee51e4a319c645525b838e071472d8dad0b8149665b6877123ce2ddc8948fbf16c2453c5ad92579c322e1a826c04900a21d848f1904ca4ab0b3c169921899f70b4c67d52538a5a11241c89090a3171c548c54c1f8396307c0e052518ec218dc1a08f269f4f2a0454d8e751f422b0c7d38ad71f562bac8d38b011f724714837914ea49f0ecc28b8512a49b19748da50a193d23aa475990a0a4971da47348f569b7b0bbc6de4e8ba2d63a2c66f513ba2761da2924c989095e262a923caa10bb22a8a922c9e71362359a921cb5916c145967459164a09b41342968762a4831dc479688131e6948fe5b6825716dd48f6296844909d948ee5c18b851c322d6c7e8516196fe2e043589160a4733c547b4cf690ed145968b59164a46f30a47845235a3c23a4c0805233a3c23b92918c35323e147de3b5861923ed48be2238ef4a45b1d848f687db201548ae3b0841b067e3c92914c737244f13d42724f8f940e47845024fb79f6e3e3c912897e9f1f3e3c4cb52259312262c4bb87b712e947e655c91f9156d45865bf91611701488e84e870f0ee148863b784350aa6487e77188131c3d484e2969212a43b) (ReplayFast.packedGroup 6 0x1dcc96d876505021d9c98a876f253a3d340c88e351e961d0431b9317a5b61d943b6876907164614218828104fe4c547b48f0705661dc49118051262e1d8c718855d1cbe1b546fe8cc1197639326bfc1911afd38e63b28283067a38e479383db0d8a3a9463a8c671cb636526c0c76907161db43b992db0eca0a0413f93151b0246147b48f0704a606447a553198aa6393276ec4bf1db938e63b2833d1c720f6a98ad3150ed14c5e1a083daa62b1cc475fc43523094b6e96d876ca6031fdc980530592ea4c143b34e459cb61d8c3b38d4d06b214b46e78e45072238ac65a4f3fa60243d297acc6d1b1d34061c587311a014bbe9778770a61b11b4221924c9a4f1dcc1778ff126233a447a54edd87323b72989ce5b041a43d2982cf8326093f6e2a58fdaa0570e2c81552f38c6e154c2d152dba5b606443b952dba5b61da41c592f30ee64c4c98880e523b6349c3b853118ed20e2c3b787312622400490980510ec601248f182811e964c3497a876f0e620e2c911865508923ff412f8741219e13a42708ce11c620e5c79f8ca31a9a1b1c2618ebea5eb4bd43b853138ee64b6c3b792f3050209fc14182850ece43cc3b88d2726194c461409150a61f19343228ddca61b09fc1408283050a43cc3b886550ed21cc41c591e324463d2c3a092ff2602012402887631c62328c8f085170a3a148c28f81011d2602b487a8ef70fc219343228f691db637747a184db1e554c2e8548cdf26132bcc0ed8af4a60f1bd42bf86eca60b381488a91a29dcf192c77353038c6e364c6a7530198a6315c6fc50f59cc243d27d3ca8d150639d454a920522b22b5c7d3516395e62bd485491631c2d4bfe6288c551bf14bf63b7855125213ce62a585631e71443e1c3910ea5f7152c7104cb9997237f297cc4a909563382979ce7d05024bcc71a8f4ca5ef315c62a8e311db61f8473052f3a5e60e2c3b4513d9c6244f41a691fd8fd63b6a8d6c34b1a1a46b466e4df98ee23fe47998df90aba110467052f38ee61da497991fd0ee639f4140819125e947f60c891fc9f4f2bac9698b0115a63e9a8fed2db0ee21dbc32a8281244639f47a587710ece01443b183592426112425a874123fa158c90452f58ee60bbc7a552f38ed218dc14292db04fe0a0414190f30ee201443b1804923c64bc63b786550dea154c81a8e1f2036130480e52ef8e7e34ea976c4411bf139b682b833f1cd94bae6768ce0a4db38c493652e98a4614743bf52e7982a38b41a28ed0a1ff43fc67052e58206042c08052dba5b61db2971d2d51f8d4b8657981d715e94b2e3b892cb19b94b7e7b48ef6a5bb0cec79352db8ee606443b992db25ba349c3b84f8f89e639b2843c3971ba9349e3b4838b01be039473e8637050209fc14182852446478c077804900a246e481287631e3639bc6d68d270afe04d46fe8e6924723e548438f691e861cac87085311f11421e6fe8ef71da23f9c1a28ced1c5a364c84390149f1340547004dfd8b7a1f842e04f958e761cdc87052dd8ee64b6c3b4838b01ca39f48ed52a98e6243da8edc2ab0552014469391b8a5b71dcc0c8877305021da47a592db0ee218dc91191e3009201443b1910325321d048ed91ef242611249299091072e382495490cf1e56158c67092dd2079476e140929d1592476c4f880511abe1dcc77087690092478c812920f259e23b446b8763225a258c8d189bd13623e347db92d1137e3aa44fe8d7125b63d2c94c918313f235bc8f289c71ace3acc7b98cf3150639d49028ad71f2a3e6c6988d5d1d4e3e8c6f4857f187e0b441668e3516da1dc45dc8283050a1d9c4bb82a3056642ac7428a8d253e45647e392d315aa2bb47e58fb1160637f456f8fc915fe35146848b09233a479c5bb8fbf1f123e3c53c904325994b762598cdca087040c0868100a0930d548074dcd896a37326fec0510ec6478c1c586370ace06fc6fe8f1b2372339c6bd8e212092410a96dc2810ee606443b982ef1e95360671a8d8104a63c227bec5d319c141a67e78f8f1a9337cc5644d299b5a1dc46ec87f71a51423e27984f1210217446704f8996c648ec8628e891f163e2467c8ddf2149349e14182811e3636b43b191e324461d9c909835921fa3fc43b8920708921b7c36b8ebb0b7a4a9c6ec8cc31cd631da921c357201d424e6bb8e6e9d073a0c5c1523b8ee22db45b9923a9f4f2b9c8e28afd22de46745bb8b61170e2dcc7c58b8319f23a2485292af9f12377a7e2ce350e623c52689c38b204a445c768529fa53e344c46b87610ec623b48968fc4a50f4a7c94351f9a3f24abc7d35259a55e4962894d2af23ce44a48499242a3474a7c68991a299eb47e494f8d1319e93dfe8fc8d13253e3dfa7c7d1f91a264a7c7c78d27211e35248348f7d16194b6695791289fc347e49578fe0a2474a7c6899122a5af4abc849514fa55e453a741d1f9253e344c7c78e829f8f47e47e34e85a53e344c7c78e849f5347e47d44de9a3f237a2683cd131a0d3dde8fc8d13253e3e3c7bb4d339a264a7c69952d59a264a7c7e24d6b9a264a7c6b54f6f9a264a7c7b74f7ba3f24a7c6898f8f1ef53e0e6898f829ee3344c94f8f709aa7344c94f8d529ab7344c6ad4d599a263562702d29f1c093dae94f8d131ed53e5694f8f949f234a7c7c889ad13893f368fc929f1a263e3c7e64cf9a55e33e26efd2af1bbd)))) (q (q (q (ReplayFast.packedGroup 6 0x26c44f88eb31612235c6b1920f259e26ec5b68adf171e271c8c189f91ade15fc99186eb0ede2d6c37e877312c635947db92d1137e235c6b1920f259e26ec75489fd1ae247945dc87610c6e440c7c98f9b1f3a35741c5876523ba014402a8fc49b7b3a9c7f05353a6a604027e2d1b1271e4a747e28d67159238847b991990b32165c6798fa314f247b45418de91d0e37c454d8fe0a20b1dc47618761071637343b3909f1a99485e90b8768a5931dc471892c9220a36f466e4ec58ee6064493b4e1d8ec20e2c31b876f0aa61cc48e58eeb0d3a38746518e2d0a3a0cfc7628d46a45741849159080a5e31d8431b910307161dbc6a3873125e23ff2646c76f1a8e32348e54e7196fe2e046f8827904ee39c29c8c175264949ce37a9272a3573e5c07291aaa0271bac80986f9210132e63b8855d19723cca99acb6d0ee22e3c89f8ccb266931de63b8ebaa71f235c3b089630eca1d8c476912d234539463b886a10aba3cca802d0051ca14e363b980df24ed4e2e62c8c5318ae44d29c4ca8d15294e1e8f38b7699972dfc5c086ad19961dfa9c2d0810c8a39929c1c0510ed94a1e8d8929ca67b33cc99e934b1ee54dee07380e51d2246c49bd4cf1a3c246128dac4b323694d7e46b896326be38146789286a7032e1c8a74f7da362398a923caa11546491c7be537f9a9a4df62b19132a6f735dc9925379869e3b4a97ad2f51e4d34666d68d18a6ef357c6b1804311ad4dd64b187650ece25dc855935aa2b345649695373952a4d729b6d00d26d94dc65798af503ae077c3be5339951a3a9c99c4cb9998632e29b7cd4d1d854cbe12a825304da4cba9b6c21d22361dba9b5cb0115a647145738d09233e44a29b4c9fd1ae13ade0f08eb69bff43d47188dfea6cf264c96753658dca2054370536380aa46e49b0d12f1fe14d7e46b876112c61d9470291a3212a39da756cead13154d7655592d2a6b73e0470253598eda06448655357a29a35bc8fc50cba1961db2736c6371cd94d5637387fd0dd54d4e8f08ca2a62f15fc98b534da38a2bf49a64f0d88821a8c21984f11e194d4670289bca69f34249a6d19d24b14d2e7028d669b3b367472152f787224bda852d0a51bbf350c760cec11bbd391e7b68e471f8d4d260b88a78a66b2d6c99a534795062a5275bc6311d6d36863b38d4d1b414d160c28f28a1e318dc6c98ce10a9a43c29a1cd67251d4d0655592d315a532063b1840719023b6a99fc55324f14cf64c4898b21d633b497c533b95be274c85089fd1ae245344e789e51f462a644fc8aaf1ade48145408fa926732a547f052bf937a4afa99bccf11ced44768b78bb922394afe4e39183139e4afa99acadf15b24ca2721c1cb038e04dc721533393f235ba998ce05137a273a997c1cb183e30ba996c13903814cae46b87610ec623b48968d6aa6532bac7d88fd7234e47147dc916f223b2ddc5c38f8522394c9e575919d1f623f5c8e28d0924b14c9609c8f1a9a271d8428b8d12a647195488d4f719ee233ca836cfb922de41b48a753218caa394a98fc7411b5a0702736cd931cd94c7619f85a4a62f195498b870f0ffa446a98bc70f1ca5397e8068e530edd3e9e6c2907719c2364c403854d1e5d32ee5bf8e8b170142e60cb91789a932b5457392011a922bf28dac4472369349690d8cdd06aa3492727c661213d4b7e7a28f4323c24b7a79ac5530dea3cd26a3cd470edd49c6215843b24e13fae0708fea9c9339247274d478e6240c26a0c4311ead424e8498cda9f8b38d47e28ee100e23622614c72f0e561dfa611c76f0aa61bd43988e1ea5ab4b547558fc71d6a29e263ad2db0ec201243b6531b8ee219547fc8d289e6b10cc33e51db9eda3f1a71cc54722bd39be25984b519b94c5630e8f189b0338ac961529b93b613dc4ee52dba3c64b6a6dac33d08123d62861c5592185395e66e8ce31cad3cfe97f8f3e9deb110c77a4dd18eca0d0437d8dd0a5b74b6c3b28db50c6e4b6c3b2929b08ca1dcc3b6819104fe0a043b4838b1b0239f491c93151cde325c71c876d032239f407291da9c731dc42248e3920c21abc3b8855d0eda488c6ec8f350da61b5435f873b1dd24b1c98d4c979e123c1c71a8c969cdf1db40c88e6f23794a6e31b827f05020a0c142876721e61dc415982a30ee61db40c887690716360473e923925b61d9498a8c35253638e48308cf118ea38d47e284c71e12308c61486af1a8209ec6a3807898eb09fc1408283050a1d9c879877105661da41c58d811cfa48e463a92db0ee61db40c8929b1c7241842ae84f30eca4c543b7919b1d62385c4b08d651f6e3e4c96889b1137e3e6c4e389d31d6627a47ce8c3516b6367c5468b6d05620a8c4bb8b091772488c7728f691e2a0b541688ac9217232f46bd8d850c16162c7268cbb0b8142e656f90b901fa27c285cc9fd1ae235741a08f271d4a08341028d5f0efa42e47c092cf1376460c4fc8d6f23ca2a647d08de91f56469c7dc8fa719e63dcc6b38e051312033c4c5529b8ed209fc140838b1b0239f491c92db0eca4c54141828521e61dc43b9876d0322488c36b929b20460cf423d9061230a38d47a48f090e82397a63ac77301be360631b82811e9a1dcc96d87650ed20e2c3b681911e964c543b7929d1b021dc43a08e3518ea11949119317240e4c6e0288762a2ef310c8bb4c759b021dc43b4838b0eda) (ReplayFast.packedGroup 6 0x3e145b98df7170633e48524f079bd6373a8a2c76d228a01243b05145a6a61db48a28f0701ca3e4c09f91b89f271da49a9876d1f2645147838b6f13622e3c07380e51d66271c0c882ef13e2012402891b9271e357c78d920f03d24b3c58481cb257e33cc4fc876f16b635bc6e18bb9233138767a78f651c6a3882783c19105de3d2a8a2c231046646e29c4c7630a5a373a883cf5b0396441c72d8db89b7b0d3476d4cf3a0561f248e54f739eca2b2292dcdeb24b53e4e9a982591f261db40c891509f271db4028876d26a6095c12c92231f261db40c8935304b20bbc7a5905b01ca3fc48dc4f9380921d943b4819112c635947db8f9325a226c44df8f9b13e234c44e389d31d6627a44fe8d711aba357c90792cf1376460c4fc8d6f23ca3a9c7d18a8d15322abc9028fa905de2b7c5c7938f1ace3dcc6798a83152a2aac9698ad915d63ec47eb8dbd0ec61da43b0857f264619548158f65271245126decb5b1f6a2c248e2916f1b7a1dbc14c8f0700e24d8a6deca791eda3f1c6a4919d16c22ee496c52f185a24b32782c19105de3d2c07293629e133c243b74cf19dfa456c6784f099e121eac7825265a4ca4b628b9d17319bd46369ba8d66999716446c992711a4948be71a82d51c4146ae6ea8ce0a6a74d4c024876ca54738d416a92a2a593418426c84d7219d4d4e9a987610ee2488c96485110772143c1db8ec2a5931da43b093530a2e0e2c31b876d0ee23b34793833f06763234964900d0cc21dcc93a819101fa46aa964d35324461db496480510ec53b0e7048ec2a5931da43b987710ec218dc766851707163c9c19f92c901be1da494c8c8ca5931da43b086371d9a145c80e877107163c9c19f8c8d09621dcc29580fd0ed2373419d87711d8a1d0480a857f259146ae770929d1c6a4a8a9a9c76123c64d4a9c4d1e30ec144167fe901519c14d4e3b6935312c635947db92d1136226fc46b8d63241e4b3c4dd8ea913e227f46b88769220a40343b8876d0ee606448a8918313f235bc8f28eb3138e19545ad8bb90cc62c247c98f9b1f3a35743b0838b0c6e2db456f8765171e440c8968dcd1c1249ec8a1833b0ece4dd46d791ed2156023c6b391e11be23dcc6798a831cea2a6c9028fa11f524e248d5922f20914d4e0288762a20b1db488280510ec544165dc87690ee21db491191050ee64d4c2bf89b111ae358c90792cf137627c406f918313f235bc4e380e501ce39f475987610c6e440c5848b6d171e332c3b487710ee64d4c06f8765244644148c690ab0db21b0497889631aca3edc96889b1137e235c6b1920f259e26ec75489f113fa35c43b487710ee6037c8c189f91ade47944e380e501ce39f43b681910ec20e2c6e68eb3225a18dc8818b091f263e6c7ce8d5d00a2015c8dc88ed271e46c46748d671a9a3dcc4bb8cf3150639d454d8e85240a3e847d48dbd23da13cc19d8cdd191e32547a18e1d199936f63b487710ee6039c8d88e7d03221d8431b9223171e37c46de8b5b0e62472c87b91572636398a6decb6d15be36f2665c6e70dea1be43b78b5b23321d841c58df1080e40741c884f31e4218ac7fe851d19aa332a7e2c7e91a2145163b786f525e146664b18d651f6e4b444df88d71ac6483c96789bb1d5227f46b891e503223e4c7cd8f9d1aba014402b91b9271e46c46b38f7319e62a0c73a8a9b240a3e847d4938995062b7c753939127123f82917c9631aca3edc96889bf11ae358c90792cf13763aa44fe8d7123ca3e4c7cd8f9d1aba2e3c476938f1ace3dcc6798a831cea2a6c9028fa11f523a9c7278fe11a9a25dc7424e1d8e8239aa978c7610c6e440c1c592f1191a335465185231c394d4e3b292230eda463404787690ee21d8431b910307164d4c087810123c2328c94c8c8ca6a71da43b892230eca1db44f8918d011e4d4c4d888d71ac6483c96789bb230627e46b789c70ee61d841c58dcd1d6618dc8818b0916da2b7c5c78ec50e8248bc3b88765011e4d4c3b988d71ac6483c96789bb13e2460c4fc8d6f138e42ac3b0838b1b9a3acc5b68bb912c635947db92d1137e235c6b1920f259e26ec75489fd1ae247943b0912d0c6e440c7c98f9b1f3a35741c58b8f00a2015402b88ed271e46c46b38f4d253a3dcc71a8ac9205633cc710919916b62a0c2a38fa3153635346f489771d0a3f845bf8df11ce208f411f9145203948be917927b0dce1bf437a8b5b1772258c6b28fb725a226fc46b8d63241e4b3c4dd8ea913fa35c48f287610c6e440c7c98f9b1f3a35741c5876500a2015402b8fc4a45f1dc4259922f088e10ac8678ccd19c14cd65ad8fe0a28b47848a253538ec218dc881838b25e232347499352a31b1dc490387710ece1da43b0838b1b9a427c6a651dd8e823b12882c7690ec20e2c6e692230eca1dc43b68b09136227c43b98bb9220a42ac8ee8e7d01be03942bf93230dd61be45ad89631aca3edc96889bf11ae358c90792cf13763aa44fe8d71230627e46b791e5138e3acc3b0912d0c6e440c7c98f9b1f3a35741c58b6d0ee22b7c5c78051237223b49c78ce91ace46347b9897719e62a0c73a8a9b1d0a48147d08fa91d4e2aac7f092d316fe2e046f886ad080e40741c884f31e4218ac7fe851d0a624cd28eed2230ed21db43b08637220644143b28ec3254a1dc41c591dd2532043c6469352a3bb488c3b487710eda)) (q (ReplayFast.packedGroup 6 0x129c3bf4c5d8ec60e6c3248c5d1a494e7e3b0863706763fd29c9c76d00921db49a987610c6e01443b193931cfa1da439891cb21ee4e7c6c25393a6a646649c9876d00a21d8c3b0876923961864815818d07161cc41cd86370aa61bd48f1805700aa440c7f48d8520c210cc8c28f4b250e362c29187431dc63a6c64e8cd509c54e7e02c9102a73b097c12c8f4aa7371f447704e9b8ec218dc2a986f50ed21cc481591cb0716440c6c28433230a147474d86b51e6a3b8c806929c9ccb39942734d018ed212e428b8d009fb7196c7ed53999ab23e029cbc4b523814e5654c8c65955e4b4286dc18d03e2436a731c1911cc544ae047912aa6d72a6455792051f564daa9c9d39300921db28d4d0611e854e4e8cc935324461d843b686370aa61bd43b487310716472c30e93930afe4db48d48e7d2006400484c85ad18ca36128d4c7610ed240ac0c682ef1e954e4e91186f5056e1d9c9c984710afe46a46e691d10ec54e4e2bf9364a49f12c49274e6385de3d2a868c76306b214b4868536b952a4b449ae8aeb26d54d0e3b489b11d664d0a8b9c1e103ae45ca98dca7921a5496e7058aeaa55b1cc43b885cb1cd216bc26a8dd907123fe260ec7710e7e159c92053299c164ca2872caed16013b9e39e8ee6a1a73a1c753935c9d5b3ab44c45297a52e2e0a99ed33d1ed945965bf916517013ea64c492f9131535760cd90d6a35b0ee462191ac9e8f302c6038f46a5ef4bdc3b14f6181ca302c7b05071a0e21db2938c663097249c2824c581076241227cecf9d1ab934c66988d5c9f3f3e747cf4d619a623e7a67cccf91ac135a667c8d68a40b48147d44e0ba40a2b62968d20515ad345668a92d09f6f3edc9684d7193fe35c2967c995259d4b7e17b87410ee14b9e9738760a117422c3b54f939f261d826ffcdff0ec5322e2618c8aa50f4a1c3b94d29827e34a273cce7925bd333e6678772a3d347a43b94c8d808a1db26dacdb50ec13ce632b8f389fb7178c7ed5177988a45da88bd1170ec137be6f787729c37310c70d51b798aa46da8c3cc43230d46fe60491be9b97086c048829121e542ce80686669dd3148c77451b58cb246d2986c4b3261937361bf8dcca05740ac3b550dba1b61db2651cca30ec14aae63692aaa1bb087c86e4d499a9242ca932cafd24c94d365698aed16023f2c9a651998eda01248cc4edd8a9a3cbc2ee85db21014d5e4fe89f91ae24d5a8ccd1990ee24d4c3b08edd076e0ee47048ee51b953b76911935323321dc472785670ec218dc76e833b1fea1da28b4c39b22d147f60998f1a9dcb1dc422392eea0ab0e6482a502f8ec614ac8174edd8ee21cfc76e52c98d522e02774c63b1dd13b7676e92caa3db27947ba507d95da41f27f5c633227d44f63b18c5322793fd67fa8760a3334664024876ca1c71dbc37a85531c3d46663b9876123c646648718feb00a21db27f5c0df021e1d8431b8765011e1dc43b1876d02021da48f0805500ae440c80e8d4723623fac6c482f32719438e3b9877126a646643b690e300a21d843b2900d0ed20e2c33086630c6e023c91187631caa37348818e0919c60cec6c08daf1c5a47b48f092c924461d8c331838b1b9a38246c0833b24f6198472a839b0e7e18dc7498ee521220f94220900f23fa40cc35e854d23e6168a964c10101ca3a4482d8d892649438e3b687652332023c9a992230ed201443b091e30ec20e2c3b18dcd07361dc439f86372206438c74992c91eba372c671833b1b0236bc71691e1191a040482d937aa1c71d8431b876322060e2c6e6839b0ee21cfc8488ee5088e1104325864324f6372c71c833b1b5e438c7c985231c153d7622384b309c9382e2af8e0b1e653b963b1839b0e7e424476f84411c6236142af86149c3b46c47704d818ace360278fcc6119b94b7616a8f4ca4eb0e4c79051fd8ec638c48fe8e329ea3172c1a885c29b9749ec71c8cdca54718dc37c92a2a70338146b64fbf9f7e4e02951c5231dd1475e8eb8760a3331d9c3b893530ee61db40c89199201a45443b48cf300a21d8a8ccc7670ee21124977534fa38a4d3a679c73f073614b42249090a16342c46a25145a3c240427c4c68d0d123e246fe520fa41e4b3a9a9d07926a54b4e55692d2a19705d486553538ee61da49a991450eda33cc3b791990ec218dc28b838b05de4a8c73e84b91b963d4471a8e210a8e49d48a492dca54745149a9876d19e61dbc8cc82ef03224a8c3b18f1f041a064417787690ede46643b086370a2e0e2c7b28e1d1e9e3d2c2bf854d1c6a03c407d8ee51e3248347b48f5d067e434c8728c1ca5471d8431b87690a2e0e2c1d9903519464a8c7a74f1fa6a60bbc3b491450eda33cc3b791990ec218dc28b838b1e3e39f425c8dcb1ea238d471085470b3645247934f1fa6a645143b68cf30ed21dbc8cc876505321d8428b838b192e48e412a819105de1dbc8cc87610c6e0e2c78f87610c6e145c1c58daf0b36387278fc763041a3d6c9978ceb20c215343168ddb1e3d33ce3b086370ed2145c1c592230e6233cc81586f50ee606241778ed90afe4d5432e865b22923c9c19d92751c763284956925b20a9466610e8772a28b45143b94d6f9d66279295fc76712ee42ac755518b9c56462a7c9ce311caa38b2722c3971c89357e6af8d630086235a8a2d3530eda06448a29151046208cc8dc50a596c2) (ReplayFast.packedGroup 6 0x481c3b1524582b24c928bcc76722ae1dc438d8e0512ea1dcc8bc8b8f08e211b46bd8bb9248a4e0c3b1903f274e4302922c767248a14b43b389751c0a455c3b99179171e11c42368bb91af62b7c3b88e3726be49144f8876916da3ff49de8a790ed23acc4e389631aca3edc4d889bf13a627a49b4914d12ea25fc4768d591f024b3c4dd918326662a0473a8f911f32358454d8fa1240a1db41048b0902ea46548658f290ec24e3c31c91e307164d0c81a91bb1d0e37c499a53a78ec61d84896938f11ae258c6b2897f11da35647c092cf138e3edc4e089d321423e447cd89f126d23e74296876d15be2c243b8844916da1da44d88eb31ffa26ec8c1933323ca4d0c5418e7515363e8490293a702963ad402b933b0ede2d6470c86550e623f8487b8e85214644d29d3c9b112c62a3454a8a8d0ec61dc42bf8ea7212a4d7494f93a6a6774dec8ee50c18a5a1dc42248fd9218140fe024876ca18343042705245a77a1d8a9afc47108da35ec56f8bb926be01443b6535f91da4d7a84ad09521464f029afca7913e2271c4b18d651f6e3e443b48eb31f3235847538a8d1f4a26c44df89d313d24da48a68a99155e4814584897f1ab23e0496789bb23064ccc5408a9526ba382c5758fb11fae47146849259233a35248ed9343208e4d7a8edca8d1d4e476a8bcc76d25b601243b04c87a71e4d0a867ccb71c99321664290cea11f1da4398838b0a2e483467f85cf211d42762a986370dea1b9c2d1833b1c75455e70287731c6e455c84e876705de321c71b87cf0eda398c07380e51fbe45e49d04c8788de03f472f53d3a5424f4a888c76d2222398a8abc7730eda455c11982312371455e8ab87731cfa398c3b64d738c6e0cec6e04c919cfa49dc71e8f4b0ede38d480685530dea32446524e5fa4ee397c7a55157a2ae1d84024876ca52b182c309860f0c22463c2e053bb81ce0394748912f1e35444611991b8a2af1d9c3b6904d0ee6455c5ac876f1c0a4b6c5c7876d222208cc11891b8a22315fc1778adf0aa62ee471b89f11cc63d3c3b480e701ca38d458491110ed20e2c7a78e350afe1bd42a986370bda4eec0d3912f1a9e40ec8dd85a30b8a39a490683c91e4237ac1c89295038d4446564927f1e0a44446b98ea70ed23acc4e389631aca3edc4d889bf13a627a47c88f9926d23e747d290f7071615fc37a85530c6e25d44bf87670eca29e46a7903b2376168c8a685c51cd2385c9068c870c5e0f3487088d70a5e358c27384eb1f021fdc9679244a31f39a48c7903ea2af1db48ab904d0ecd455e3b9821d05de1db476280e522ae35748dc515793e21d943b9876d22ae1d9c70292db0ed226c44b18d6512ea25fc99d80510ed94cee4768d591f024b3c4dd918326661d8c1ac821d1c6e0bbc5848ea71d8a039475989c71f6e26fc4e989e91f223e649b48f9d277e2b245ad8dc317722e3c546933b26c629e299dcadf138e274c4f4936923ca3e8c6f48a99155e4b445758faf234e26ec2968a8126762a545b7935d04c22b4c7eb910715ce47148b792d916c2467457e933d0c5a2bd28dec2ef237a3b128abc77325b62e3c3b68e051c6e25d43b391571022178c2f287690dea154c10e86370e6249fc2bf91c1253a376c671833b04ba3a442d181511e35455e10e87691d66271c4b18d651f6e26c44df89d313d23e447cc89f126d23e7439890f71c6e0bbc7b2855324fe2b2476280e515be2ee431b897f0afe3a9c58493830ec623b42968d591f024b3c4dd9183266647947d19157043a4d8a8abd1111ae629e481d91571502385c7fe936a9ae73b645464fbfa0c2400e31692a0a22343dc2a98769071618dc888862d2006338281ec9bb230539b62bf8e6ca4232d6c3b78fad15da4842702c76d1c0a41343b34ca5a4f632929dfc76f043a063416a8ddb04a63c22713c76f043a389a6aec1591ab948468d392109ee71dcc10e8aed15a60bbc7b9503fa07e4efa867cf2b219e40f46704e0598ea4d4a9a1c9c726854cf657e920126124cf47e34f07830a069c0e58f5b1e0e0712922ca99155e4b445758de916de3eac8d3936b15024ccc9228b011c0a47144c4898b214645bc06d8b7719763efa67cccf91ae5484690892d6a0fb2b4c83e53158ed24c543b0838b0c6e32f428b8ca11b0e422c92e53d38ec21da428b84b1241a172c92e53d197723f829e7c7611b5e0cfc87f4ea39c523a8a9e6c4b1073614ac6fe8e6909cd4f2e27b8e78a2e33ee4569914f15da45c29e4c76909e212cc2158f42994332843b452398716145c91c53c79c6a326a9e2d1e323c2328a899c5670c9244ca9e1ceb31ee94f066c990fea7274e4c024876ca77f413c9d7531587124c529c9d39325b61d82801d00323994ef6028876ca7771db402b8d26a27b314489e517383b645ca804cd9320120d3c6ca4d4595fa35129dcce3119454ede37f869d1dd54ed66a48d44a17742ec73b53b3a3ca2a629d8caff1a8932861c58517194140fe21e84f1207d424e7129092a75f364c83b835121314eb63f684ea9fff3fe47ff8f2aa7570e1c30e86029a3b1d8419f8d1d1c594ea671a8f4ca74f3f1c993ce0b1a924c9a7abc4b120c23d5a9d2c38b0a2e46129d1cd6d1add4d36684934ca71738d47704d578892433a6b4cd691aad4c063b8930127154e868dc876ca07f13ac3f6903e9d37460c9994ee3894a))) (q (q (ReplayFast.packedGroup 6 0x273c1558b8f0eda2c245ad8c7f14f23a9c5409269152a48149ae8e0b27a23abc2f185e51f5a35345dc93bf1ee6469c9ba8ac916024d0c56991c523b645bc7e59264a7a3381489a82b7138e1d94855896326ee3de49b389b11376273c4f887691aca3edc4e089d321424da48c1933323ca2a3454c8c7f14f249a45408f911f363e747d0920516b61db41558b0915be45e40289195971e4e3c9a18bb9194945e6024876c98ff31fc3b6529f8eda01443b48e050ee644d415b9393207e1d8446b82ab26a63abc5ad89f10eca42ac4b193771ef24d9c4e38d651f6e27044e990a126d226c44dd9183266647947c88f9b1f3a2a3454c8fa11d662c243b188ed271e4344896934312ee2a0c94f8e75152a4b4c8bc92051c162b547d68aed234e2c048e2916f232a381415593531d5e2d6c3b48eb313622e3c15b8a8d0eca42ac4e3896314f23a9c7e68afd233a2d845dc92d8a32b1db49c98c7ea07f01243b6513593e21d9470290ab12c61dcc9bb8f7926ce271c6b28fb71382274c85093690ed226c44dd9183266647943b891350ede19543b68d51033e3e447cd8f9d1612023c980903f056605e40ba919521463ca47528fa30ec61d849c7838b23c618fc9a18a831cea2a6c90293d115be178c2f2873f0ace3b9497f934f25954f463b88b8f232a1dbc70c8b5916da4f443b487710ede195498087610c7e0e2c3b7873121c605bc7b4843324d94f4653c8e8727a140fe3b891350ede19546a8903f0bc617942b38ee519ba38ac63091d30b6d40fe4f887651c0a42ac4b193771ef24d9c4e38d651f6e27044e990a126d21da44d889bb23064ccc8f28f911f363e7489a876f0ee238645ac8b6d161240fc9c18761271e4b6c9a18b8f15062ee499a534f98be3e4a89ac9f10eca381485589630ee64ddc7bc9367138e35947db89c113a642849b48769136226ec8c1933323ca44d453c8a811cea3e447cd8f9d15363e849028eb30eda35440cf8b09011e4d3c15982a5057605e40ba8b8f1e523a94028805700aa1d8446b876311da4e3c8d8912d26864e449bd90d32372410c8668e0b1e2602d4059897702023aac0838ad50efa2bb497081ed1f622c0456491c517724d329a7c57f1aa21dc49a785e30bca1cfc2b392cb18c2474c2db534f93e21d9470290ab12c64ddc7bc9367138e35947db89c113a642849b48769136226ec8c1933323ca44d453c8a811cea3a9c5468a9526ba382c7c88f9b1f3a2a6c7d092050eda2c2456f8aeb1f622ee49938b8f269e4d0c0248051271d428e028876ca64f1db496d80490ec144d689a93271aa21dcc5dc86d90da21d943b6819f1c0a40fc3b092db171e428c92c532796b635443b987650eda067c702903f0ec24b6c5c790a30eda1b443b893270bc617947728cdd1b024ca2993c7652156258c9bb8f7926ce1da47538bb9011e40fc3b08b6d0ee23f849c193270ec544d63b287730eda35440cf8e05011e40fc3b092db226a0a9415d817902963ca402b8055274d44d65c78771226a4cec32a8bb90afe496299dcb5b13e21d94855896326ee3de49b389c71aca3edc4e089d321424da43b489b11376460c99991e51f223e6c7ce8a8d15323e845c7808f207e1d845b6877116122b7c9c18763271e4d0c5dc9327267547d63b6814b011e0824794805700aa4e9e9d391b1208643348fa51358ee21db42f185e50e7e159c9658c63258644d292cc77124b2178c2f285671dca3374630936aa4b327c43b290ab12c64ddc7bc9367138e35947db89c113a642849b48769136226ec8c1933323ca3e447cd8f9d151a2a647d08ea7155e48143b6903f0ec218dc980873107163acc3b88b0915be4e0c3b1938f26862a0c54a935d1c162bac7d88fd7238a342492c919d1a923f1c94f8977091a122c238846d272e312c6578fd926fe37646fe91dd1f2a19b473e92aca72f1d8c3b087691caa4e5c88192f726794dae8e985b6a67b4004670513580a21d8a851c76d011e0a9415d8179029605dc794805700aa07d48d892c52776410c966532980a21d8a993d1e3228b1d8431b9144a6574cac834d28f1d661da27bbcf7720d134ce7558d3325a64c9a99dca831cea2a54902933b2651329653c90d323b6382c6a48aeb233a3ec47eb8b61234e47148b792d89aa331d48cc4d6b8ed235ac6a8533b9d4e4d728a2d10322893546759928e9e0b1dcc10e8f0498ff1dcc3b7821d1e0945163b28e711be2031c010914520154cd673a8a9b1f42481456f9338a2f33a9c7e35157a6ea4d0a643ca791d4e2a0455792052671496e56f8a79269e434c92d8faea69f29e486991db1c1635245758fd7269d48ce808915b24653f8654689c712c635947db89c113a642847c88f9b13e24da47ce8fa50ed226c44dd91832666479454c8aaf240a2c2456f8fe1152a4e0c6438a829c0b38148ab9179266a1d9c73e876d242631fc3b8871b08921da425987731c6e354473e876d242631fc3b8871b089235340248cb3195e3f643b08dd909be47743b786a10d464e0c8f18dfe9aa3354499d87710caa329299dc76f24ee1d047ec835719b948c69188766a66b4b6c3b080490ed94d7e2a985a2a2f31d9c8ab877122f21c6c3b3846f0ee2481c3b180510ed94e966d493a4a18303f402b91e8a74f03940738da526f532162708c8509d145e68bc876722ae1dc438d8771277a) (ReplayFast.packedGroup 6 0x48fe3b78b6d247e087464b4f099e124e0c3b14f0590223c143b0838b0c6e1dbc911821d1c4e4f1c9e9539f8ec20ee49cf4f09a4464c9c78484b10ed13c2681f9223264e1dcc63a8fa70eda38dc3b48761076618dc911838b1fea4e7c881859f0b26166c9aa8dfd201a3c243b89239278e389c867906098bb343432e8e3b0ec614ac62e51098a1a142c88453cd8c1e18449e65135896214ac7fe9135263e319c1f7927098cf12c42958ffd0e921d1c3fe8c670c8a0fd41fc8dd51b2637f487f90411e124d54378907898cf1ff43a38749096214ac7fe8c6718f60fcc6d385bb1fba32bc6659354a63f4c7c32283f50c9a37546c98dfd1ff6404c343868b09c14c7e7fe8c67201237ac1f99015263e369a784ce090d0e1a2c691503f80921db283cd0811ff549c629584b11ffa319c80483e924e2369c657921aa0af1d8c7fe8c7b18fa37546338d930c9a19143f090ff1db6104463690570df21bc4840877f0e6e139a7d3cfa720f21d82633cdd520113e9e63a8e051aa20adc2bf877327261da4911932709621dbc10e93530c6e48e428b838b09e213cc7348c97213209bc7d3833f18ce477c1ed5239a4721da289ac6110ace4f32645c76909621d846808517071618dc8a48f4519164612993ce05264e0aac89a876d161240fc784857f1ee64c846af85e5213a01243b04d5f8ed22ee415b89c713621d9485589631abe3de49b389bb139e27c47598d651f6e26fc4e989e926d2460c99991e5151a2a6453c92691d4e2a0454a935d1c163e447cc8f9d1f4248141558b8f15be2bac7d88fd7238a3424894919d1a92476c9a1804900a24e3a7b9d1351e1240fc702932705561dcc5dc8e37056e271c4d887652156258c6af8f7926ce26ec4e789f10ed23acc6b28fb7137e274c4f4936923064ccc8f28a8d153229e49348ea715022a549ae8e0b1f223e647ce8fa1240a15fc584876d171e1dbc5ad93bf1ee62b247d88ad3234e45e475785e5160248448e2825f22de324496c8b61233a2bf47e591db252a455a8bcd32716b63c2470282ab056e27c43b48eb3138e258c6b28fb7136226fc4e989e926d21d948558d5f1ef24d9c4dd9183266647947c88f991f3a2a3454c8fa1139e29e4934920515022c243b68adf22f201448ca4f09a64e40fc3b98e3726c61db281fcb090eda27c43b48eb3138e258c6b28fb7136226fc4e989e926d21d9470290ab1abe3de49b389bb23064ccc8f28f911f323e7499382b7151a2a647d089cf05562e3c9a98eaf0ee64e4c81f87611e121dcc9c98c7e9e1329e47538a8124d22a54902935d1c163c245dc93bf1faa4842784ce0505561da49a9877327262d6c7578eb3138e258c6b28fb7136226fc4e989e926d21d948558f7926ce26ec8c1933323ca3e447cc8f9d056e2a3454c8fa1139e49a49028ea715022a549ae8e0b1f5a469c2bf838b0ede08745c782570e7e3c2471a82d51e322b245698aed160247148b78bb925b22d848ce8afd1f96476c73186070c124d0c73e906b231e4dd2993c771264e1dbc32a913527a201243b653d18ec24b6c729532793e21d9470290ab12c61dcc9bb8f7926ce271c6b28fb71382274c85093690ed226c44dd9183266647946a89327171e4f448fa8a79150239d47c88f9b1f3a2a6c7d09205226a2ee485188ed0ec62c243b68e371d66023c0ba935900ae01543b088d7271e46c49bd912d20924d0c9c88f051d0e336c56f8f131a6602d44bb51f58eca381415d82a51c6e47d29e8c76d264e2e3c6a887651c0a42ac4b193771ef24d9c3b8913526423a9c5ad93d10ec22ee47f091351aa24c9c5dc87691c0a2e3c3b8932127a21d844f887652156258c9bb8f7926ce271c6b28fb71382274c8509369136226ec8c1933323ca3e447cd8f9d151a2a647d08ea7155e48149c18763271e41249a18a831e0a2b7c3b08b5b16122db43b88765011e4ce48f191449fc33f848248f0524b601444764fe18eda01443b1525b93e21da44d889bb23064ccc53c8a8111ae1d844e389631aca3edc4e089d321424da48f28f911f363e745468a991f422abc9028b0916da1dc43b2925b1fc24d0c5bf8b8123461ac43578e769e0b1dc42f185e50e7e159c96553d180921db293fc81124fd4a7e5579204a26b381489a82ab171e0adc54687652156258c9bb8f7926ce271c6b28fb71382274c8508f911f3627c49b48f9d16121da44d889bb139e460c99991e515323e8494f93d10ede2d643988f050ee61db494f819f26c644d2782ca790aa61bd42bf8ea7150249a454a920517724d747058f051d5e178c2f28fad1a9a469c9ba934323b62b545768b01238a45bc96c8b61233a2bf47e58ac90be2168c62f8d7b1c76323c8714f0593e21d94855896326ee3de49b389c71aca3edc4e089d321424da43b489b11376460c99991e51f223e6c7ce82b7151a2a647d089cf14f249a49028a8105562e3c3b68b0915be32949a1804900a24e3a9b1c05700aa3fa49b180e51cc54f463b493d10e6244d43b9821d0eda4a7c0cf8e050eca023c1778f050aa61bd42bf926b00921db2935c761071618dc6a7903b0b4617141a28e631e9239f4124824324d64832782cf050ed94f4694f89f10eca381485589630ee64ddc7bc9367138e35947db89c113a642849b48769136226ec8c1933323ca3e447cd8f9d226a0adc5468a991f42)) (q (ReplayFast.packedGroup 6 0x15fc387924b8ace19242db50b5852e42d29e6c29122314d669ac815d0ed94886910876ea35b42042ee8d2ca6b34d643b94edd8ec218dc1a08f24a46f48dc78a5359a6b23b743b083b3204a1da276ec76300a21db2763c20f05da3b1a9aace9326a949160c79244a57737a47d5521ba4323a7262ed0af24923382993c119264d4176086905ca4431cc43b787052441370631b83411b8136a604e8286a333033466f53579f3e4d5a9c9c77116de370c85f53559a1e123c69550b7a16e34bc9b34e0585d61df2889c77105de444a993c2eb256948fe14a8e96a16f3de49b390b7259d347e2958d1e9e8f1dc41778f46a5934b245bf53a3936226ec9d1876898eb27946b85361a6c2336a6eccf330fee37628a4c57f229231d491f86fd24464c9c702935527260adc3b891990cc635ec6d4923f244631d437e932726aa38149c982b70ee245248cc85e50cc2343437287470e92198c6bd88110eda1da462e84b10e7e14ac1cd8ffd243645a495d8ffb202a338433f868b1db9317602287629b534e7c3b45393a44631d491f932722924e4c6d4876f24461bf49aa85e51c76178c62e8811235a1db402287609b531d9491f829922924e4c2f2922318ea1bf499393550ed212c46d49223264e45249c993cd0ed136a63b0939f0c6e145c1c58da9249646142f985aaa79b1db49e680450ec54e4e3b9876d03224e4a9cad14d27294e4e3b2923f0ee64e4c3b49223264e12c463a8d5105de1bf48a4876d26aa40349df8f491c6a411c98a51498afe38148a482b70ee21dcc63a9353247e1bf491193270eca4d5432a876f05324ef43b48e37056e1dc43b1852b09623ff48658761273e39b47048c7b1ba945262bf923f24464c9c3b98c7526a638dc37e9355201a45241778f4918763d2c73e8769186638147e182431cfe4d8c3b64e7f853a0a7c73f8f4524fa38d46598c79200232343b08c8b18ae39b293ece3b24fa4e7a7a2d22326aa1da43b68f45201a3d247a58e7d221231e471a900d227246ec2f890f9186e415a7a2ce3b00924e7a7e1d223264e31d491f86fd26a64d5465987731c6e40348a482ef1e9238d47a58e7d0ed238143b7823d1f861d9491f876f0532488c993877318ea4d4c71b86fd26aa40348a482ef1e9208f43b68e351e9639f43b48e0518f2415c7a284f109e639b402287609f8717a42f58fc31f124e94022876ca74b1d849cf93a49f131da480692230ec614ac7c48e13216636b46498dfd2212492a7a2d1091e89415e63c876924461d8c82b8e131b5a37f42e585c5221248328a4cc7526a6488c91f86fd264e4d543b98bb91c6e1d9470290ab0ee22db432a876f05324524024876ca2932a347538a7912c635947db8f9111ae358c7bc936713823e6c4e389d321423e7c7d287610c6e4d543318cb322922c243b68655171e1da44d88eb309624e7c80f8ecd137638248c18c7b20ae35c41069135229a23bc54c8aaf26ea14a47fd8dd51f1d415e25887630a56415a8d6cd0d0ed212c428b838b0e623d142778ebd1942340471591ad26ca33843a487470aa2156c84785c11e5e19043599216a6031dc432a9300a47f488c9938c75247e40fc3b087690716145c39891851ed21db43b98e050eca1bd498b857f26aa1dc48ef900d1cc6023c0788d12a47f15fc81f87610c6e381491f82b70ee23e9c63a9223264e1da428b838b273e34f42f185e50e7e35ec9658e092326157c30693550e921d1c7ae86f1245534f63b9876f0eda34f41158229237134f6911932718ea3e9c81f8e05247e0adc69e876914f21d94855896311ae358c7bc9367138e35947db89c113a642844d889bb230635c48a6939f0ec20e2c28b84b11d663e447cd8f9f0c6e1dcc3b7876d1c6e2e3c91c84f109e631f47668ff5222e31b48cd8e1715be2c244d882b716da2ee45ad876f0eca023c07e929d1dc22b2471a91f924663dd4057918c98fb1dc49118c7d1c12143c28886e09a7b48fc91193270ee63e9c3b6903f1c0a0aec3b48e370296477c3b782091e5234f47fa8e671e1208ac11491b89e13052c1048f2903ea07bc3b28c352432023c0798efca47f1da43b99223264e12c481f87610a2e0e2c91f8eb31d4e2a343b28e052156258c46b8d631ef24d9c4e38d651f6e27044e990a11f223e6c7848a791f3e3e945848c751f4e2ee43b68e37171e26c44dd91831ae2453454c8f05271e08348ad876d24464c9c3b98c751f4e40fc78289c7171e2ee45848f091d4e2a343b28e052156258c46b8d631ef24d9c6b28fb71382274c8508f911f3629e47cf8fa51d6612c43b08517071648fc4d889bb230635c48a68a99271e08343b78e37043a398c64b923919364cbc27884f3047e023c0788ceb21e1456e3b8915b226a23ba8adcea7151a29e43b290ab12c6235c6b18f7926ce271c6b28fb71382274c85089b11376460c6b8914d15322abc3b0838b0a2e3acc7c88f9b1f3e3e9431b922317721dbc71b8b8f0ee2456c3b8939f18fa382428785110dc1456e7668ff5222e31b49ba80b1015e11248088cf122b603c471a8e3f1eae470c2ae920a990f1d8419f84091e454dd656f920514f22d6c3b788d71ac61d844b1897726ea359c7ba8a81190e32948cd8f71082e240a9c7c7610a2e18dc5ad876f0ec64e3c1d991032016359c8cd8f75190d3c169cf8e3724463c12643cadf190d) (ReplayFast.packedGroup 6 0x32a407f80f723be1db4028876322d24084687876722aa157c6ec8d2b1a3d4556817876c9eaf1dc4960876f0d4240bc3b64c6b98d61702817d141009201448178760a2cf03f4829877305e6379277dd28522053c763b1839b0ed6347c6ff83550aa218646bd93a91e3932a62588768a28345043b180510ed93cc622087710d4619547985141a28203f48298e630ed945063b8914107361cfc2208ca90ed145068a0876100921db2777c76506823bba8a0d2c10ede450462c8c5120a603f477d8f2f0ed6459c7ab51418ee21a8c32a85670e1e1cfc7994efba5821dbc21987689e5f1dcc1788de4a3fb04848fe5117819612b43b2516d9c52343c248916ca6cb19248355275870e49d2691cd0f192534ae7149223092634aa779ceeb0fe63bca789c43509114e7e23a91b4a0a71db402b805520a638943b95053a5821db402a80570ede1dcc7f493170ee14b069608773045208ac8dc876c98370e1465151278e0a10d489352dda5ba1dca808c767018e404460d8dfa9b230b546c85337982e42bc99b90eaa5834b043b580fd0ee60b547a64d1385aa06246894c99851e0acc1434d1385e60b2a764c767018e3b22650c12f1d3d491609492449ed708248384dc78ee2158c6f08dc6a5834b043b180510ed9340614792db050d3bb61a08eeca4a3048c8fe5275880e187493a52c1a5821db407e9298a5831db407e92c125be3b12960c77325821d843b4838b0a2e03fc07e91df01e649446808f4d1c6a3dac8c28ca11ed2344a928c52b25821d84928876d0ed212c428b838b1932414c07f80fd23be03cc9cf80711e26343c6919364a73f14ac96087610ee61db43b48517071603f48ef80f3237233a47b5939f222e33741cb8f4d1d8a38d470891850ece3da47978efaa6cb1d841c585170c6e3dac9cf936524f6450466e86fd0a8e455494e8f4d1c6a3932797c2431941494696087610eca14648ef925125821d841c58768a11f08247945365a22e49447684eb986764752650c7690ede0b543b587610716145c71a87650dfa0a642588ca11d7239b2863c38b218d4af64bb87670ec2235c89692bc9f1f200c2d24d579aae1dc268fc7630c92347a750c771055208b47505375a362336c6bb9325824e4c926c8c2ef1b21379e1778de6a6b713ac9ad84e2a26b4b7c93b4ecd809201648124edd8ec2409428f838b0fde3b726d5c765068236aa763c111055e3b1a71cc6611c71407e1ca861d0c294dde7db93771f1943fe7fe90151c0243fa649c7671d3a1e546db52eba15e4bac8754dd99bb21dc2859c70f1c561b9a81ec0df0ed226c481e4e518ee21c3c72853a59c1e33ac6904e11a5be0bbc7089090a28f4b7c6f252b98ed226c495c4e49870a392295cc9c71d664ae2724c76919fe39243968703228d3e260aa8da8a0af38d47a451bb8ee63a449cd4f239e461dca89cc769070a44e28a7c5cb1b293c8e116816302ca3a4473150978b96425a65fc76f086a1bdc65f5359a6b248fc3b24fb195a62bb47d891a71f723c8c8a75109a33a322e6f98afc9fb716247ed539b8ee64e6c71e4d819a1e020c2705241a5be0bbc9204f6b8ec20ecc8124d2586fe328a7e1cfc30b55468e1058ed49c0b0b947024e4385e6390a879c09121e54c166b19304a247448c8d187649acb393431c8f289a2b34544c48fb71aca258c4b087b513154d863b5863904014f0e9e187689a7334e49b04d0d9a1a34926a9cd531ed5411e6a990469eaf3d5c3b44f358e623cd273fcc4d1cfd310e6218d80a2bf195c8af4d1f9a3e1d8a91fc14d247d41562f29054a76f4edc3b75089a1121dba731ce630ee5493e295924e991b46e43b64e398bc638e26f2c7731bca3d2a61dc14918754eb69d684e89dcf14c47734d5d846235727b0cc071ec134866908af2a6a74d4c85b4c1181be4b9286dc76d02aa436a609cc13182243aa72cc4651cb14b9e6c791e125cd4c1e38793069df73bec3b24c799cfa38d47704e6ba5be39aa9adce7d25be3d2a677ccef1c1d4c16982935aa18301548604cb382521dbc71a90d5085e1da278fc223205939fe3b28e950df639fa78bc5cb1e2d325664a8f1ea4fb07cc0f692189a432bd48548d209e8b1db41078f28a6c71d8c7188ce107263b5a619cc330ed13b260148d98a303460402a805723723b247f64e7f885a449a9e6c21b02ba4f32828cd930afe4c748284fc38fba169a619c3851d7136063878d80a17b42f43724f01a6aa1ecc7804f63827e3d8a85bd0b7241d30ee09d8f62a71b1dcc0c8938c9e472e1c5bb916f238a37cc58051979c6a465a7accf591b063c8c6d1911f1e753756028876ca1971bd47205353a6ce3b2c907535b92ea1d9c3b289611d964d6a85dd2df1e95457e2a4915e9ad735ac85d928ea62b1dc438b9240a08f3dac99953bf95fe46728b9c1df22e546667b484351ded32a62959090991332246548ce0a17b205c3714d2d8ee60bbc7f48f4ea35b46b42ed8d2c9e4f47840828f269deb12cc77a521b8ece023c90d50b79f1a1d9c4bb897f216d42864dd89d521413afe3b4851f1d7d3a9675291e30ec134967158d249adf082460fc143183d4cfe99f876e9ed7358c7c6897f26ce26f47b58d6f0ed14eae31b93aaa39b172c8e653c39ede4f0a8edca7923b54db6116936ca23f07ec88f50eb9312262c87587651d961d9c85e91989aa3))))) (q (q (q (ReplayFast.packedGroup 6 0x479454d514da29a3e829bad14d15353ede7db89be9adb3edc4e04f919f6e3e42891d1231ad9359e8918d669ef3448c4de4d639ac63de27c6cd631f1935666ac8f78a19331548644d39981a34e26b2cd650ed544466bc91110ee53fc66068ff09e4b3c943b04fef9fde1dca808d0110ec932660a68c989b4b36949ba4d539aa64f0a8dec76d237a1dca9d1d1b90ed94c6698c876a9a7b057469e4d7f9afe1dca993c2bb264d4c960a493249b2306246c84e7f83221db2983c655260d310e1068dce9c230bcc7084f67811a3d9a68ac3951a29440688087609f4707f47d14e398b0a38e2622cc45188531266248e7ea0ab12d482a513b98a244ea673c3f71aa14ea6024876ca193432421884889a634da46984e538e2a394a70dc58b1c3542de6ac8f8c9c370d5470d50f3845a43ca9a9c9c71d664d4a834c4f324e943fe90c8efc9fe33fa47f84fc59f8a43fa985d30b1f9d4c8e38793229ecf02047b34f6f9ede41a26d8cdb10efe1c2c2e04f018ece3a4c6878f00a4033f2c90052bda01a4502903d2070ecd4c663989318a6234c443b94c8b95961dac7e58c8a98d731ac2db4d15871213cc30e8f209e4b0cfc9558f24a49312c42958ffca2d72dfc5c086b922d626244c58c13249232ec3b284ab1edb42ac3b353ab9af64eaa8c1c77303223d2271ec773032238f2603cc0f180e302c3b98e2523054b4e9ae92d325623db276ac2b51da945763b3802b056e457283dcdd320f5473631b91cc99ef1a7467b51558e0a41d274ec155050d3a8e72d8f289b6f1d9c6db8ea31d39444e0a6809d1931471e6878449238e444a880d1011c59431e3b0840b0a3a431a6f2d2df1bc944ee62c913a9a7b160c8654d218ece25d476591069c0f1bd42a48e06a2bf16148af4ca999521dc27f7cfef1b1536763b68d9d1a421dc469e871125821dbc8aa80fd0ee606442da91469b3b367469e92c10ede34843b88e1916da2d648298adf01fa477c4bb8d151f221db4584804900a2235c3b188ed0caa358c95e90b7137a27047548f9b275237cc8f9818514f21bd47cf8bb91e9a339c9d18e350ed24ae46b8920f0a2e12c48f28c872272401c5658efb205e47e29d4d1550b661dac07e92c10ede34f49d48d210ee21d9c3b6865500a21d8c0248d9d22aa477c37a8553267e4bf49db869f190e142c286851b0a2a1bb485e8cd926b21dfc6638fc2a59738d47a64d9d8ec201243b65305a60a359a69ec7731a7a08dc11c91b90ed93c7678e8d9c9a7b34843b892c1262e1dba6cec2f303123672907c76f0a9e4a42643c7610ede18dc2a9900b190e41146704d219a42483a6bccc0f18121dcc1188d78a41f03f43b9920f0466398c3b6520fa3721db2690cd2104621dca690c76d01fa398a677ccef1a413e8e083829b19f53e867d08fa325622a629bbd37711da356490780fd20794dde028876ca42f37ac8308ffaa65b0e5c7044d7799b635dc99652078e2e481a7c0cd631f014c762788e6926393e9e7d3876a9e7b364c98ed31d1e79376e0c68ddaa2bb1d9c041915ca6671dbc2a786a11de53e3e8e685cb067e3e3a81ec9f1207a4cca883c97f26cd3bce779876e9e37054c78d4f5b9eb6441c3b1521fa43e1dba8c1c7731fde35fa86cc34121b13d1e3b882b71e8d42ee3b982ef043a3d9281fc7710ee640fc3b6805700aa3fa49c580e5217540fe81f876ca6a7274c4f4503f8ee2443458487710ee6015c02a8fe90092235c6b18f8d00a223b481f8763225a341c9a98769136226ec8c192171d664ddc4df89c713a627a490991ef031a34f453c8f911f36478c5b78bb913e21dbc5ac92cb19d2470463d904d1e460d6497b8adf171e3b6c1778df31a5a04fc2048f07224a2b2c9ab52cb8ee21dcc02b80551fd23a449c54d3d8ed240fc3b887730eda015c02a805123de3fa43b18dcd0ee6398c8868e910ede33a48e04fa78ee60bbc0c48f4e9a3f1ad435b877ea1831dcc0c48d2ca07f1d84024876c9e471dcc116938b01ca06241778f4900920144791921323721d843b190b9027e0d640d29106a6e72a347539372a21b1dcc0c4910ca42f1dcc06f8f2ea3071dcc81e8f2f230534ae3b8876d00ae01547f487729e571dc43b981911e96112496f87710caa1c4479552eb887e1c34253849ca49349249755155a2aa1d84024876ca2ab455496091df1a56485c81f876d00a2430496f87630a56347c3b7503f8ee606443b65217a5821dbc98b91549a3f19543878f3e9a571dcc07e8d2b046608c48dc876ca2ab1dc407e91551a57398c3b651558ee21dcc119823123721db2810c15d1ed549863889260a2d33984654cff91bb1379e6f38772a28f1dcc7a5844924814e2e3b982ef1bc9339e3b991510f8e379293cc76f0caa3fe4670854f24f140be0ae8b8e9e633cc43b84f1d80f6030c64950bb80aa015c69c91b89eaf15fc8044d39824a34e287ac6a121e945066bf8772a1eb1a8c87a514f869e453a829c76d23be03f4960876f20a645047ab805700a201243b090bb0ec614ac78e902f19ce47dc3b98d89271542ee7ab876b0bce414c07e90bb00a21d8c29580490ec2015c8a092c10ede477c78e902f19ce19746bc8e509eaf414c07e8f571cc61db28b3c5491f853bee3b0876319c2082477d524f8da61b5c9274eed9dda1d927abd2c10ede1dc432a8f570ee2459c07e9053228e) (q (ReplayFast.packedGroup 6 0x3a265c38e889c3b0b5470e4e018a4e14c43bf52d9a34e4b6294bce8922c540b6767902c99df32ec6779296a0db1dbc5ad8dc320d947ae5b991eb22c73e2c8b15015a52638648be4da9854636a28bfd3b31502382c54a91a726ba3ee47eb917e9a8313c46a04fa19d4e3e82960cea7253d3ec67e0919f1f613cb636b86cf1e59337e5c38b831f16337c6b453a596de1dc49d892931f7a3f046b492af1f0a2e1c5c48b7f170242b45b9827316c24e946aa4ec183c607943be517d9f7245c27d8d3871f6147e65b78771170e2e245bf8b81215a2dcc13991f89b332d6c6cc51079a5e441a8b0d2af22c245f26fbcfc11bed458e9578d68a23b3ebc57391a71b2a44726accd591a5e341a88ecfb9238a44729c9cb8716c23e2c9c98d6919bf3a249574d9996c236628cdcfab20fe469c8cd51719f823ec65c38df79bee35a28bfcfc1238a45fc6b45201a2fa4aba6fbcf85255d45fe8bf92ae9b332d6c3b78d99218a3e149578d691bee46767de916f1b862db29b3cb611b313eee5468ea71f4933d67bd8aff19e9355657e8d549fa33f445c251e7a3ce3eea69cd1e716f145be8b78fba9b3345bc5bc4d9595da2c0a7d7caeb1f5d3e665758b029f233e447cc4f9b9f223e6a7e0cbb91f813e2e5dc8f8aa55f2ee49575099a1323652706ce0d1b3148de91b8772a19331648644c0f981e34e2650cca10ed532e6028876c9bb7376c3b953379ab24cda791c1891e453d767ae87729fe3065c7f84ff383163fca85bd0b70ec53d7e7af8762a2473de48915121a24248ca7bccd631ef13e2610d82ab1f1131ae6358cb919c1341e68393669df73e0c77d538f94f24e3a83bd09720ed44962e591249b4f19246d34d999e1636646878e932121489e39c92269ecf03947b34d71938e3acc6b852d996b61dbc5dc8ad515da2c048e2916f25b22d848ce9201221a2b229b9cea7151a4a0c94f8b6f0ede370c5ad8bb915024dcc9588fb11d5e45c48868ac8a7534ea466f8773046e08e48dc876ca24b1dbc7fc91251b254ea69d487710eda03f473153a98afe4ea48b1876d0ee606448a88cdf1b3a3b0496080fd1e964b7c258852b202a38046f392cb2492477c3b08655273e394438790311c6237f419f8d250ac634328b1d3bd0ec5350e3b581291fda06d47884d919d2236427c4c28f1f113b06960876e9a932db43b88adf1a923f248ce8b6116e643147c28df71ad23b046a18b8324762dfc5c091631f9d4e5653c8a8d1d4e4e529c7ca8126e53c169b88fce9e131cdc7714e6792ee3dda8c6c773031237d27bac9b11a7540163b7873125fa3fe48024fd795be3f5a98bc76d03ea3ca27ebcfd725622baa705cadf1f5e3eac5758df315923362958cfa12562382a9e0c1910ed944ee4ed89dd227614249e04cdf99be4c5c960876ea2c71ac413c916299bf1db43b981910ee20bbc07e8d2b1e9534665468ea725c548ce54693b3246536566ca85bd1cb63462808d01119bd45665418a9522b144c675392e29c87390c8989138a277277489d89daa4673a9c6324e8794f24c6c7438e0a998f331c8ce528b8ed62b2c6f9928a98db031463651719bd233647d691a722e14ade8f092b6a3374714836cbb920d933de38386ef19ed43ee155822d1ae9365e3b8870f1b2d4a3617382ca9aeb02448e053998eca25848579398a46f30947b04d3ba70242f2810d0210ed94b4e9698ad2993b314462a901a9e671dc42b3870f1e66327469d4f1f82ba3c7a610c76f0ed60b5414c812f03e24b44610814b246e35d4946802102e549fe3b586371ba649fc87d4c6d9e0e49547a44e9782ba3a5a761c70f1d853fd66e9812f1f8531f69ae8e0aa47318d42e385a49fe705447f94c21825e0b546105121a766448266cca8119b14cde9a893371ef148ae9a89380a48b08a49224f5d85de08747a44cd9a78633628c9c5631bb13ec63b58acb1f613cde6568f369ddb1d9421a8eeca6af1dcc177822d1e914496219921ca5a31dac09782d51e2132061bf8cfe9e771dac09782d51e7532f665e8c8119c142de85b8f5f92ea1d9c476876111ae44b47c18f5ea3f347e45b0512198ca44849684f0785d20b8c3be4edb843a2d62692c5171a493c8e17282cf1e9d31ee9a989b3214132661118c989917070c3e381c89e6f1dbc32b8f369f4f38d43988fa69b973f7c6e54e21a23e07c47104e498ed243847245201a402322a88ace3527353c0627391911e0213927afd351131626243b188ed1ebe44528e0c2951d39331e56f8d48983f0bbc60f5359a53e4ac49024d219ac634844b15399a7324d2a85bc975216d336663292d125634ac454a522582ba0acc6d4538d8ee60bcc9c65115a6a244547bc52cf84460a1a68dcf69086a1dbc16a8d1a9ddb1d943828eec9fff3ffc3b84d639ac64d9c96792251f0142f63b48eb324cd47e68ce93a515f940be3b188ed225a3e0a77dd28f200f4d2c6978d66a2733f9c0e981d9243136ae28f8daa985f1da41c587311d7d4a369469237185d35c64e78c749ab335649b392cf244a4e6285bd0b712fe4b3c690896327314ae695c876a9edb3de49a889631d963db44b052b98aa61cc493f902a9a633e446b68f9b26a634c28b4d1690ee13c7678e8766a63b13cc98e4f2b9cc63caa683d0b71a0d4b4655892d09c172ac47055205956248127d0caaf1c1547968f28fa0a787) (ReplayFast.packedGroup 6 0x1d843b38977215601448838763205e35b463d89b1225a3b749a8936918d6258c74d914d251e43c4540931b15aa4f0c9ac92b11fae2b9c7058fb522c14f1e74b8769278e3b6c3b687610c6e06446f38771238e1db49e381911bce1dc474b87691db640943b285530e621d8431b838b00a23c7c37a87631dd2487c8448d1d1c0a393493c8655201618bc1c884f30c564edc2608e011ff5471e3b391c71baa484c3b1910300aa015c8f492df1c221c4437a9253072e3ffc19d923118c64d7a955c5530e621d8431b838b0dea4aac75c8e1f208a10bc6c2927b0c06475419d8d7a9db7478c3b053c7a78e1db42bf8d0aa78f1d848f18a79138e235c7c687691d663e443b38977220e35b463d8f9f1d2e1db45c78b090aa61cc43b0863707164094955876512c642ac7c093511ae245349e38adf275227c40478e9b00a22a0499593c31d0e4d6498d8fd71db629e43b487671d2e40943b290ab11ae3e344bb910712c63e049a893c7275227c474d8a81138e1db4028932b26363acc7c88d6d18f63e7c6b8914d27864d647438adf171e41e46f9877116da38647634edb959239345698ae71db6386432a8f3503224e7473182ef04b63b647858eb69e6b2db47d88f351c2d3b6e7eb8adf1f5e2c248e28d090eda1dc45b78e631db6447279ac6a31e694f1e3b487671d2e1d8431b855325561db495c90551d7201443b193c70eda06349cd82d5035a308c6ae8f691ec232329e3c771278e40243b653c7a0d2351a763c9f1161241fc7d88ae715aa26c48784e979d2e1db2955c761067e4aac8804cfba34e2b4c80a8c672389388e3be8e2303e6041c67d52e5812e4b94763818d00aa015c712928d278d3a5e74b8fdd1efe35fa946c2cf251936363b48d8d0ee21dbc37a865526661d843b291270a3e10d46528ee1232e345c64e93b91d2941063b287612082449a702c18d0412057479481f31efe489474c8d9d013a410c1468e05256a0b2c16793c69e571d9474a91269b5736ac3b24e979fba1dac3b48e971e5601443b14e978ed63f749388e970ecd3cae0c68de70ee208243b090211bc61dbc0ae8f7f1d4a3cac7a591031ff24b7c9294e9781223674821815d031a3a647bf8f231e960bac74b52718ec2378c3b787690eca10d4893818d0dae32947708e351a2e49c475f4eed831a057474c863f194a3d1477082cf1d2d37be3b286fb0ec20d0428f8c49271a37bc8a0876f1c6a40347768435197e48742358d171b9201448f18cdd0ec64ee61bf93b8a13708244b088d712ee3e043b3876b1be62b2c4f88a791f1a358c6b68f9b1ac231ec9b4914d1bd23eac3b487610eca147c0c48eed00a21d8c4769041266e4a1474d8b0900aa402466c909b16b241fc8d391c5202a0bbc91b4fdd8eda3f743b790090ed53f767ee857f1a1546ae3b091431cde0e5c8818ffd2355342e8658d0b0caa398c3b84fdd8eda1dac7ee90090edd3f767ee87710caa15fc387911a9fbb1dac3b3876d20f3062417792371af246e26d7cce1070a36ba893d1270ec941063b0834121de381c938c37f1d2941be63391c50ee22dbc9cd8fb905aa2d6483751099f964422633cdf321c94c7e6f98faca21f443c3b550cfa0fe47145698e27a5262b9c5c3919f1c4e4a5a976c7710d464bb2785cf0b0ecd3ae631b865b0cba337493d8eb8a7a74bdc9814f0b818e00a478553c782ba3a6474bce231d2d42de3b08763225a23b446b89bb1ab242da713cb61217d3dc65b08b87217e4a5a652c76d046e08e48dc4f7f846e08e48dc4fb1a38a3eb46848fb91f6142fe3b88b6d1c3242fa852cae71b2a4ec485250f58d3a1a7c70090f4a187337471590c298d7235c476902f200d3cce7998ee51c5631aa6a1cd43237132863b58ca103724d1264dd0dd23714e664b088d70ec24e6464d4c3b95a63f5c57391609e2f102478b537988124de278bc34f1e2d45865b6877116b61dbc8e292931f7a45846fb4d8980ae46e46c48c3aa68b07c49a24f059cba3c12852d293170e4efc852517b8eda015c8bd539f9f6e3e6a67cc0510ed943c646b87610ec623b4878502f91ae40bc3b051a196b61dbc3b58ac922422b4c7d78ae7234e36548e28d992526467c7de916195e62bd48548fc10c6245846b44fcf9f9e3f4c8d0520196c234e49978df71f822dbc6b48e19240140563b88b6d2029447656f8fd715a64714573911d252642b49978e171f82467c67c8b61273d4c2656f8ad315ce467c9df90a926123f248759130a6c345645695363a3c64d8a6a5cd4b26c14dc69b88f7e9b83154c3828dc0a3871bec6e050f1a25a3aaa9c4cb631a7147e65c38e1923f139163b187670e2a39149c45131951a44c2997d16f1f7a38645b74c9b9cee359a64bc407194546966e191a4a013015402b92869c8f467c9df90a91c8e3f226d9c76708921c5c1ac852d1b6534867c68d20a3174c348c550778c9241da960d3b32581390e06380c3019203147214df79f5a467c8d38b611f7a2dcc5c48df69a474a4c8b8cb8f22e133366769253199a3f9c691514fa29e3f14804515b92c2448a83ed07d25254ad615d92b4a4e711949394d0d999a3fe2692d12324cd4ad608992b4a0df41bc8ef517f951a4a0c753929f0ee21dbc6e18b5b16de4dcc8bf5107a20e358a728cfc116c235a49cfcb73255e2e247c251df9bce458c924cb8f1f09))) (q (q (ReplayFast.packedGroup 6 0x441c8509369272a3ebc94189bb208642ac3b58f4d05a21da46c68b5b0ec623b4817912d1dba1db44b1938d1d8a3dd47b789c705d62a049c791db1d663f5c5698fb5276a2b9c9498cf51f7a2d848628b73252e2e0c91d8e5d26e13e461118e630ed946863b6921f2342487c76282ef0ee24b7c9c68f910ec21da46c680511c721da43b092a321c6159c387857f171e1d8c8688c451b4e19241cd8ee7265639bc1f68e64a34340243b54f91a43e40243b4921f0ec2363402890e3151a3a9c4f88a790ed2487c9c68eb311ae3e344e38f911ac23e945648de90ed63b141778b6d0ee22b7c5c787610ec623b48968edd12c6358c7bc8d6d18f63a6c6b8938f161246826c6cd8d012e0a443b692718dea088c2bf92711bc61dc43b5902b0caa1c3c1c586370e62154c6e091d51c6e40ec6b983451dc23d2c12492df263a3b446fc91e11d7a392c737866d2325363699187710eda49c610e8e62a43f1db43b0876f243e27c43b2805124e2478c3b18dc10ed606346c68d8aa4e31d843b790e30eca370456588d71f1a25846b18d6d11da1da46d58977205e4cdc7549369272a1d8c4e38e9b271e2b4c3b0876f21c61d946e0876b15962a347538a7911ae3e344b08d631ada3e6c6b08fa51bd24c7c5ac8c671f6a1da4759912d031a36ac4bb9271171e4c8c5848b6f238a41bc6f9929322d626c47e68df6a1632b7c6f990b09e4b014485b521fa43e1dac0c6876f1e4a362c8a88c07046e46e2792c76f0dea438c2bf87690ec23c9483b8d0b243e1dac0c68de6a0ef1dc46cb86550e1e159c99986a30d3e01443b1839b188a3b9c6fe8e3120ee39a41c28e491e4239bc302915e9b17063499187711b1608cc11891b89a171dbc991877121c63c9490f8acb0ed21dac0c691152736342c3b793230afe27c43b0912d00a22a347538a79138e235c7c68eb31f2235847d28de913623edc9a99369272a4c7c5c78b590ede1d8447690d1216e1d9c4bb8e9b215631ac9c7928f15a6476c6338fcb1f6a4e947bd89631cc610d475f900d1a2e0dfc8394d0b80a21d8a991c57f26453c96792921f0ed606346858de700a21d84896876f21c61dc49838e1916da2b2c5468ea713e229e44e388d71f1a1da47598f911ac23e946f4876b1be62b7c7d58b5911da4db423289631ac63de46b68c7b1d3635c4540938f25063f5c5698fb515ce3ee46a29293170e4a5c85f8b611612498a792c0510ec54db64768761225a1dbc3b88e1916da2b2c5468ea714f2271c46b8f8d1d663e446b08fa51bd21dac6f98fab16b21d9c4bb90ab1ab240bc6b68c7b26a24da474d9395271e41fc5698fb515ce3ee46a29293170e4a5c85f8b611612498a685d21f1596438c5468ea713e229e44e388d71f1a1da47598f911ac23e946f4876b1be62b7c7d5876f0afe2d645c78d0b0ece25dc8558051220e40bc6b68c7b26a24da474d9395271e41fc5698fb515ce351480a8e6326da1c3c5b79293161237da9d5c5530e6210bc21993ab19c1487e90f876f0afe1da4398819122a2403499f8f250ece432c60382372741487e3b086370ede353c2e285530dea35cc2bf903b23aa1da490f8fdb1cde48341e29054a43f1dbc3b0863721c615fc8ea86f50aa61da43988adf243e35e473182332371487e3b89307243e42246818c8f1d2e47841e28f9702023a4c9e94e978ed23a5c7538a8d13e229e446b8f8d0ec21dbc6e089631ac635b47cd8d611f4a31ec9b49283253e18dc2bf903b0e621bd42a987712112385c7d58655203638645b68d4f0b8a41841c58b592016101c1c88e551e422c2472791a7136217b47dc89bb15923a6c9ca938f219d3a5e0288762a0ab4154955520d8ede1d84398838b2419438e3b493a90eda438c3b28e970ed23b743b193c70ec24a643b2876f244236ac89387711a0645727c9c76f0aa61cc43b0863707161bd432a8e392666487c844842f1f260cfc19d93ab2061438e74b93c70eda4e343b7855303220bcc7a5900d00a21d8c71e8e3504121d8431b876907164a8c37a90e3267e3c943b38d3d0a5a44447528f29218e1dc488181ab20624edc90790612632402c1c88e610c56130466b923ca10b08dc8dc4f258aa601443b187610c6e1da41c5912b23c2478c02a805720163c947f49084a79b1da43b2876123c6409276dc09705224b6c96753c7a78e3a5c76d876d02ba1dbc3b086370ed20e2c9e691e30ec14f3681287651e3e025c9e682910ece4b3c90992db1ba61d9c3b8844904460a4438880970eda3b149de8f4d23ba38443b1922f048a0e5c7ec92e707be482276dcedb238e1db49e3876f00a2474276dce971db6471c5c793c71b3a4cae53c89c711ae3e343b48eb31f2240944b18d631ada31ec7cf87650ece42ac4bb8f8126a235c48a68eaf16121db45ad876f0ec227c474d805115021d8c476932b27864d64896931b1d0e3eb475691a720122b2456990e522c226c495f8fca9d5b1db410e8e62982f24144818c17082e3ab28e8c7690eda1d8c6798771043a398a76dd1e30ec1471e3b68191278e1dbc93b82ef1d2e2e3c3b491c7204a1d9476d92df242638448e887710e2211243b0876322860e5c704936f1fb2427a76dc76927523b6a61dd1a71875471e8f1876098772b7c61d4edb938e235c7c687691d663e4453c89f11ac21db40c8876f24ee0bbc56f8b0916b6) (ReplayFast.packedGroup 6 0x3c940c68b590ede2c243b48adf1bce37cc702877116da2a3470c9283253e3eac8d38fb9262a301c8429140a62b1dbc3b88e1916da2b7c5ac87610ec644b44768a79138e3a6c7598a81271e3f5c98a91c51c4d4a463b79257253a1b4c36d86c30eda1da43b0876b2222154c39887712522478c02b8055184638948a05257a4ae01443b65257a4ae1d943b487631dba1dac3b690090ec64cdc92b87650ed23b743b5876d0ec21bec2bf83412472147c624929d0ede449c82084350da21b2c69a87650ede10d40c6851f2736445468b918506fe395a69ac7710ace34d46f08e310ee218f43b186490afe0e6c6cb8ed721ea0e142798f211caa181483150d98ec20d0428f90d91b5d4cde584876d24ae1d943b487631dba2b2c4f88a7911ae3e344b08d631ada3e6c6b087611e1e23b499b8ea926d245346f4876b171e2b7c6f78df31d363eac66c907f238a342484d910d16da4f349c78ad324c62b9c6cc91a51f61426e92b87650ed21d8c76e876b1be62b7c4f888d71f1a25846b18d6d0ec23c3c47693371d524da453c8acb0eda37bc74d8cd920fe3e6c6b0914d1bd23eac58491c51a1206345c7876f16b2426c80a938f1bed495e92b80510ed9495e92b87611ea2495c97789f111ae3e3447687610ec644b46ac8d6d21563d7c584876d21a2497c7549369201227c453c88d71f1a23b43b08763225a35646b68f9b1ac2453486889770ed23acc5c7876b15924ae47578edd1bd22d6c4b189b12532411c7b789c71502336498d90f11f5a2b4c7e591a721ca45827a8d0d10ecd4bbe7af876d043a398a7afc76d24ae1d8c324857f0ed21d843b786f5257206347af870f0ace195499992ef0ece0d647a8936324de445464e52ef8ec23d7c3b7870f26421da492b86f50caa4ccc3b692ef0ede1da43b092b9031a0bbc6bc923723714bbe32a870f0dea1d8c324857f25de1cfc1cd92ff1dae38c41c28de509e63c84302915f1b9a32527afc77124ae1d843b4876f25721db46bc938b046646e2976cfe92715495e9de87610ec644b44768adf0afe3a9c5c789f10ed229e446b8f8d0eda2c240c892570ee22db438792ed0ece34847af8d6d1d523e6c7cf9369229a4a949c682f3257a1dbc5ac8e3f1bda1bd470c8c9d12c64ccc98c91e30ec14c6698c8df31362448c8cd88ed11ae1d843b1912d224627c47c68d211ada3d7c75493690ece1da44f88a791d66484c9e9926723bd466e8cd8de9253e2b2c9ba8637207645d454053198ec61d84718876f253a4c643b451df95963362952ca7911ae3e349768d211ada3e6c7af8ea91f3e27c49b4914d0ec61d9c1ac87612286495c3b8870f0eda4a743b492072426112436892a523be3b14708920b072e158c6d052eda4ae1dc43878b6d0eda064458487610ec644b44768adf0afe2e3c4f8876914f2235c7c6808f1ab235b47cd8d6125da4e34087912b05e64af43b78b5923c2478c71f8e5f13621bd470c8c9d21424ccc7188c1b26d2321c6518fc3229a1dac565838506fe15246f98de9203642346a6919b19d63c749ca52ed93e229e446b8f8d11da1d843b1912d1ab235b47cd8d61011e495c3b68b09171e1da49a99369229a477c97691e30ec14bb6976900916b627c453c88d71f1a23b43b08763225a35646b68f9b1ac24d4c9b4914d1d66271c3b58ac91dba37a44b189b11ef2359c74d928f15023364705931b278630ea976d29d0ee2477438787630ed21d8432a930125da38c480493198ec21dac1c586371a9e4f4c98193191946335431790e0a3bf495c3b8870f16da2c243b08763225a23b456f857f171e27c43b48a7911ae1dbc5ac86551c324c048f18c230ed62b2c6f98de92336336474d925f1ef237b44b14c238ede195437a87690ec218dc398903b1a8e308c64384c12789495e3b68d791cc608cc8dc50398ede1bd439890389bef41fc8e28b591f56469c565876f15a6498c5738b611a7237dc9978b6f24ae477a9e6d3cd213640243b7509b95be2e3c3b487611b56426a85ac1f3020e42d2765cd3b1d964a6c4b18d24a07318dc2a991d52072308c99f8fc30676330c9d550b99d464e840d490b8a62b235c3b08ad315aa2b2c8ed8dc1251e258c6b34de5989e315c9b1500d872a13cc8c84c1b8ec217146c98e3118353c5e19f8f169daf1d8c3248d931e7a3f0c3ee854f20ea38c41a791e31dad4f163b084072789395e3b28c491cad4f163b083851ffa3a4c9e28100a4df1c5c2b3926f087e40346f29314a4bf1d9c46b8f8d12ee441c4d889baa53b1da49d4929ca43f26c48504d8d93624e0294ec76d253a36343b28769243e378c766876aa53b36343b2921f0afe1bec94e8d8d0eca3b343b4529d8ed60b5494e818d2736403492f87709b1b1db46c690e30ec21da490f91a11f221dc42b382230e1e15fc6f180510ed61d8c76e924b258637f471491358ed63d349c681911c6a44d493f839b1cd245247808e391cdd36363b6876921c6487c8d082230afe363438a8cf525ba1dac9c68ec5242601443b8844925be42443b086370ec6494c1cb91431c12355c95385631cde44148a783eb22053c165b68cc716c243145b9929717063c1491d4cf58446398c3b64d8d9b1a01443b64d8d8ec2487c8d0809721c6088c3b38f9116da4b745648a8d1d4e27c453c88d71f1a26c49cf8d611f4a37a456f8fb712ee)) (q (ReplayFast.packedGroup 6 0x3b3c06f8769244a088c88c902d0ee21d9c6798cf90ec5489681087730ed6489492b876d00a21d8c06f876919e63332912c77324ae03943b69225046e46e2912c77324ae03940738ecf012e1dbc3b386f52042037c3b6876b00a21d8c1cd818d1d321da473e8761244a0a4c1468d5119b647f47cf873f0caa4ccc6888e31240646d431e8635250a478c07a8e5b1da6452c76f8c6922da33dc9138e00a36b1d8492b8e7d0ed2037c04b839b0ece03940738ecf23fa1cfc3b786f50caa4ccc901833f236a1dbc32a925701be1cfc07280e71d9e1d9c15986f50ed239f43b091bf1ba632cc7798e070d0634328dace07236a111c36f8f2d20f6168a7cfd2570ee6039c07287690ed6037c76790211aa2336c6748b0916b22b2c53c88d71f1a26c49cf8fb726a63e7c3b68051216e35c48a68de9138e273c7598f1f23da336498f91a715021dbc3b386f5215625dc3b1818d1cfa1d843b88b6f237e374c6368e29005247ec369924f0dae1b54364865d1dce27c47e18e55251e403c98d8cdd15a60dfc63391c525263ef481b863d250a46b472d8c1719fd40de53c8761206e40a465d8963170e43c46779296a3f731b4714877324ae03940738ecf0ed21dac06f90211aa2336c3b6818d0ee246fc6e98ce90ece489414682930ede0acc37a80510ec60e6c74c8e7d0ec23bcc6598e5523f63a2c31e8635250a396c7478ed30a620f2c2048407078e347c67f8ce10d664202745c76124ae39f43b4876b0ee6037c810876f0eda063407280e71d9e01443b18e990ece0acc37a922505260a346a88cdb0ee246fc6598dd31de631b40148e071d163a82666c0fd207d480e688906119c2480c6664cef9f9633ba659cdd30ece0e6c2178cb321aa3d2462d872d05d20b8c82e921b1a1e360492684e50a621b7c94e4c6d8ee6495c07280e71d9e1dac6a88cdb0eda06343b891bf1ba61d9c912828d0526025c3b786f51d321d84636833b0b0e168c31f8f4501ea371406292551e0e3d3a636c77324ae03940738ecf0ed21dac06f90211aa2336c3b6818d0ee246fc6e9813b0ece48941468293012e1dbc15986f500a21d8c1cd8e9916122d6473e876118da1b4c92786d50d9238ec32e8ee713e23f0c1bf8ec90c7e18f47a291ad01ea3c046e2925518b53b265658a7911ae3e3492b89b1273e1da406f8fb726a63e7c85b8d71229a37a43b589c7139e3acc78f91ed19b24c7c8d38b6f15024a3c98d8ad318ce47149498fbd0ece42ac4bb8763073639f470390ef1d92258c5c090f1170e44245b091ea98db495c07280e71d9e1da406f8d5119b61db40c68771237e374c09d8ce90ece48941468293012e1dbc15986f500a21d8c1cd8e991cfa1d847798c6d0ece32cc62d8f491c1a03147834c6d99ba39541bf8ec91a3a18fc7a280f518da3712764c7710ece3b247808e0d09e603148858f071c253b263b392df18b63c0c1678e8b20ba3b226a8c0570ed940863b9925701ca039c3b5917b0ec240843b4876f1aa21dbc3b9876b0312495c3b090210ed2037c07280e71d9e39f404b876d205608248f180f500ae46e43b18f7f1e52424c09c91fd22061bd461681a125be0bbc64587711bd6344432a933320c233848c88ccd0ecd3546820902b0ec54466148821b22314a6656f8df320fd359e46b87610ec623b48968d669e3f25dc3b387610ec644b4635504985ea03ac0e0528b95be4a2a67dc76b159633ea69dd10926cd305e1e58ed29d97235c3b08ecb182e34ea823cf79139d320e3b0912d1d66271c56f8a7911ae498c6638edd12c64afa64bcc9720e948d664b92351905495e92b8772a6f34de43b14d079a0e4d444f890bd208e25846c6d0ab1b19325e64b8760a0bf0e14203905e9c0f1d8419f91031c0e39526f1c4490e2e127292bc7692752495a815c0510ed9325e1c28c96a53b46b47e15257a4ae4a7481587690eca1db46f18ecd0ed549c67088ec4a53b40ac3b4876124ae4a743b786dd224d3d3602a8e2499f74c7c67d502b8eda01443b1876d24ae4a7436e902b1e9a495c3b6902b1bc62b2453c88d71f1a1d8c3b4876b1dba258c6b18d6d1f3623b43b0912d1ef23aa47cf89f126d245346f48f0f012e0a449388b5b04464a7436e90490db63c7c8559043151a4e5494192990c92354492b876d2056088c7314d518ee235448358e2922693d367a692070ee13d361118e62a5331db46f18ac904462c2453c8adf25323b147318f4d1eea3ebc4e382eb16da26c41688a81271e469c75990071fae4a3c8e291db25263f247de8f04a0574a7492b86dd0eda1da43b0902b0ede1d8c94e92570dba1d848248ea70d9a1b4c36d86c316121db404b89f10ed242ac821929113623c947028649262a1dc4999856720724b947768f8f0e7e3cc46549363278a16c48b38e6ea0731dbc3b88e190ace2db453c88d71f1a23b43b08763225a35646b68f9b1ac242849b4914d0ed24a7436d86d320722b2c6f4864916b21b348999097272a41ac4bb913b263e40bc8d393811f72499c9c78ad318ce47149498b87252e42fc5b0910923b63dbc4b1851f0e7e3cc48f18c1aa5231d8c92b8097252140ae815876d031a1d8c6f392070ee140ae3b1876f0dba40ac0cf8de7240e1dc298ac76d031a379a702c9f114f2235c7c688ed0ec21d8c8968d591ada3e6c6b092570eda26c48509369229a) (ReplayFast.packedGroup 6 0x2a049c78fd71d4e4e7c6b08fa5253e382c3b18adf1d66271c73e87610ee22dbc8c68b8f27263b744b18d67251e476c9da8d0923aa41b29c9d18d171e29e460f8a8d13e21da492b877301be235c7c689b11f6e4d4c9b49283216e3a6c540938f25623a9c9cf8d611f4a4a7c58490baa3ab1cc48ea518d8ee61dc41778b6f14f2307c54689f10ed2495c06f88d71f1a26c47db935326d24a0c85b8e9b15024e3c7eb8ea7273e35847d2929f1c161d8c56f8eb3138e39f43b0822d231a3b744b18d67251e476c9da8d090eda2c248c18cc71c6a4e1c7de91d50ede2d6c6e19392a3ab18dc3b1857f21ee47549818d4f18ae3af41c8905f0c56172429183c51bfe18bc700518d8ee61dc41778b6f14f2307c54689f10ed2495c06f88d71f1a26c47db935326d24a0c85b8e9b15024e3c7eb8ea7273e35847d2929f1c162b7c75989c70ed62b2c8c68ad30ede2d648588fb525264cbc584926316c22dcc5c492971fa24a2c8ed928f207e3c7a6a1c63f1a8641c260dd0a9233d373e3b1852d07224bdc6e78ea4a1db1d943b390ab12ee1d843b1912d11da258c4f888d713623dba864c7690ec2147c1a086fb08ca15fc86490d920e243b48f18c1aa1b315fc37d876106821da42d285cb21b140861c8905e983f307c3b490210ec21d948f19024983f307c07e9256983f495c60f80df0ee5307e60f87610ed2416c810838b0c6e478c81a4c1fa77a1d8a82dd05b0ed2495c60f90210ee6326c3b0914d20021dbc1c5863719e60e6c29687711bae361482f8ce120664a8471b91caa0b74ef43b151cb9c6a3d7264dc76124ae1da4810914d183e40043b7877301ca1db4028876319e6326c3b850018eda0e2c73e8731261a40040288d850ec6472c8a18d7a983f495c3b980e501ce453460f877108921da43b09021071618dc73e87110eda416c0c8820923c6014402b91ef242646e43b18ffd027240d46a391b11fda321496f8e6b1aee072c8019216990b321499690909fdb06240738e91236204e47f64c1f8eda1dcc177925701ce050c8a687690ec240841c586371cfa416c0c88209039607046f58c1f1d4a4ef4794805724261d8c0d18d2d1ff640d471a8fbe983f08243b982ef028606440e081cb183e495c82d80e7229a4ef47948057207e34fc6188d2d007a30f46a5514da4ae453406f8772a6b3037c3b9514d8eda27c43b388d71f1a25dc8838d6d18f64da492b8773207a29e454093c31f3635848a6935921ae1da475989c71d9e2e3c85590211d9a3abc8b090211d9a3abc58492570ee627c43b388d71f1a25dc8838d6d18f64da481e8a7915024f0c7cd8d61229a4d644d890d70ed23acc4e38ecf171e42ac3b090dd00a22d6c4bb876914f21d8c78f8edd251e258c98d8e8721e23eb496c5161a2c2495c07287690ec2491495c516180a22d6c5849257136229e43b388d71f1a25dc883903d150203944f890210ed21d8c78f8edd251e258c98d8e8721e23eb456a91a721ca45847e58ac9248b49148dc50dd81ca4ae486e91b89d9b2c2492b877320b627c43b388d71f1a25dc8838d6d18f64da481e8a7915024f0c7cd8d61229a4d644d880e501ce435c3b48eb3138e3b3c5c7808f21561d84810838b0c6e39f4705820903224ef4752876311da3c7c07a8ecd01de015c8dc9035225a4a3c4b191b1248a3aac98d8e8724a22b2456a8cc71fae3f2c8e28d091a921d9c15b8c1f1cf640426a4cb6d270e3ef46a48b5b234a1cc48008e171f61435e3b692570ec21da481087730ede435c584876124ae1da48108ecf1cfa1dcc82d8a790ece235c7c68977220e40f454089f11ada31ec9b493c31d6626c44e390ab0ede30bc4b18f8126964a3c743931b1f3635848a6935907161cc48008d1ca1af4ae402887631f26435c3b84d1d8dea154c5ac8b8f0c6e2b7c7058fd7041206449de91a7238a3a943b188ed21e234746418ad51c2e2b9c9004ecf9d9e495c06f87729d9f1d9c159808f24ae1dcc07380e51d9e33643b98f710eda1d8492b8e7d0ed240843b9838b0ede1cc4800910f19f21d8c1cd91e3230e4aaa887d0210aa61da439887610c6e064417793571db2069c887930299b30a449674f718ee23dc481087691f2637543b14f718ede2d643b88e1916da27c43b388d71f1a25dc8838d6d18f64da492b903d14f22a049e18f9b1ac245349ac8e0b0ed23acc4d889c721561d848108c2f12c63e049a5928f26363f5c7da8fb9161237548e2876311da4a4c6418f70a043408407e9256a043408466c876924ae1dcc06f80e50ed61d843b191430a5a1db482d91e3207e46e47b58ce9248a1dbc37a86551d1a4ccc8d54cd9a0421db43b389f10ed2495c3b980df11ae3e344d88fb726a64da453c8acb12ee441c81e8cd915023acc4e38f1f251e4c6c9cf8d61229a37a49128b8f21821dac584876f16b2435c67d50c18ee61dac92b80e5248a46e286bd05b031a0394073805723723fa486b8209218206a479450bb8ed64a6498f8acb15a642c46848adf15ce37cc9318d9924022d6485d91a516da3ec2900d2011b314086028876ca44b48943b9876b204241043b7925701ca039c8bd50418eca1c143b08769224e147c1a0925701ca39f436f86cf0dba1db467c876320823b9c31e863523c646e46748f2b06fe360c67f8eb12102412c7185225a0421dcc92b80e501ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2c248bf910919ce476c4778efa9e3f307c7538a8d13e229e446b8f8d24ae1dcc4d8939f1ac23e943b480df1f6e4d4c9b49283253e4e548288b5b1972313c7078eb3138e3c7c94791db1612442285ad2570ee61da406f8cb90afe03940738e7d0eda025c14882230ed60b541ca84f319da063485a8fdf235e37d490a8287209e40342728c3f1d261d9c6878dcb05461dc42b38db7018a3f9c760812d1e2230d493e50519972495c3b48e7d0ec21bd48288fc30aa639b46b987310716313c62b84f327563d0a7e1c76919721d8495c8d390dea15fc7e18761197234e45658c4f18ae383c73b937720be01443b6505f8ed21d8492b8e7d0ee6037c89b85230a3a32e41ca8d3901ca039c3b190d120be1d9c3b686211b961dc46cb8ffd0a6237729bbd37700a21db29bbcb8f183e27c43b492570ee6037c46b8f8d13623edc9a99369272a32e43b092b91cfa44dc28f9377271e2b4c63389630a4614741ca8ea7151a29e49cf8d611f4a4a0c94f931f0afe3acc4e3876311da4344324905f257e1d9c4bb86210c4a3f2c8558f7b1a8a35546848d9916de159c9918ffd19aa36c27e1cd931f8619ac8868d96a0a334e43b98cb90ec21da495c82d50dea15fc92b8e7d0eca0d0428f84350eda44dc777818d1b2641448aa8c731fea3f0c7ac866f07863afa884cc67238a4c7c7da8fcb2212480269cc76f1972495c3b48e7d0ec215fc37a8d390e624bcc7368c330792345269cc76f1a72325c3b24d39a77a1db465c8c1f0ee61d843b4876f2572495c90a89f101be235c7c689b11f6e4d4c9b48acb272a325c9bb938f15a6319c58491c51d4e2a3453c939f1ac23e94941929f263e2d647da89631d66271c3b188ed21a244b495f876712ee3f2c88490ab1ef62d8469c932f23f24a5c79e8c4f1c1e3f3a79ec6f50afe3cf43ee90751c17478c9bc5137870a44da64bc76d00a21d843b4851f0eda32e490a83410dea15fc3b191e326f2325a65cd2570ed239f43b08cb90eca147c70590bb1d6235041bf876b221a315285dccb90eca1da485d8edd277a1d8a62ac77118aa31443b283410df6437c38786611b8d42ee92b877314f2307c54689f10ed2037c46b8f8d13623edc9a99369250632e44b08d63207a4e3c54092b11d4e4e7c6b08fa5253e42ec92b87731c161dac16a818919721d9407280e70ec2088c3b693bd1fbe1d8c6a190d8a1772e3c58490ba9c1729e460f8a8d13e21da492b877301be235c7c689b11f6e4d4c9b49283197225846b1903d271e2a047eb8ea7273e35847d2929f1c161d843b2851f15be3acc4e38e7d0ede2d646d58dc11f6a25dc3b58acb1f0206246f98ad315ce42c48d290af21d242b49a58e3522de4a3c8ed8fc91aaa2d8469c8b87252e458c85f8f8526ae2e3a8d2c76f0ec232e43b28c1f1b8229e454689f10ed2495c3b980df11ae3e344d88fb726a64da494189611ac640f49c78a8125623a9c9cf8d611f4a4a7c58491a519721db460f857f0ee61d843b28dc10ed606243828769224e147c1a0925701ca039c36793bd1fbe1d8c86c863f1d46478c84b8c96a34b2e3c85d4d999b324e1c8d2917c997332e460f8adf1d4e2a344f88a7911ae3e3492b877313624e7c6b08fa50ed2037c7db935326d24a0c94f8eb3138e39f43b08763216e3a6c540938f1c163f5c8c68b8f21923b748ea896316b6359c7da928f23b64ed46cc8b09198d43268c68b8f183e29e454689f10ed2495c3b980df11ae3e344d88fb726a64da494190b71d362a049c792b11d4e4e7c6b08fa5253e2c2485d518d983e46343878a79151a27c43b492570ee6037c46b8f8d13623edc9a99369250642dc74d8a81271e3f5c753939f1ac23e9494f8e0b0ec21d8c89688ed0afe2b7c75989c701ca039c73e809721923b748ea89630ede2d6c6b382911f6a4a3c8ed93b50eda2c240c88fdf198e4b3c5b092db1a7243146e9919d252e473491d92570ee6307c3b480df13e226c485b8e9b271e29e454688d71f1a3edc9a9936925062a047eb8adf1d66271c6b3928f23b64ed4753939f1ac23e9494f8e0b1f6a2c246638b611a724674862929701ce03943b68fdf03221d843b1912d11da370c6e58b830ece25d47e98dcf212a3dda91dcb6d24762dcc5c18df11ce2373c6098e66a19329e460f8a8d13e21da492b877301be235c7c689b11f6e4d4c9b49283216e3a6c540938f1fae3a9c9cf8d611f4a4a7c705876315be3acc4e380e501ce1dac5658ad3216234248648a79183e2a344f8876924ae1dcc06f88d71f1a26c47db935326d24a0c85b8e9b15024e3c7eb8ea7273e35847d2929f1c161dac5658ad3216234248c6876315be3acc4e380e501ce38647d38b6d1f721db45848fdf24c64e1c5c39297217e4a2c5b150c98ede2d6c8868b6d25263ef43b68b091fbe498c5b090c5252e48ec945d28b23b64a3c78f8d672192258a7d3d18d0caa1bd470c8a79183e2a344f8876924ae1dcc06f88d71f1a26c47db935326d24a0c85b8e9b15024e3c7eb8ea7273e35847d2929f1c161dac5658ad3216234246f981890e1e1d843b1912d11da2b7c75989c701ca039c116910d26ae3e9c5ac8c9d22de1db45848fdf24c642e45b08f571a720e146e78b871d7e1d9c4bb929712c642ac741518d94f2307c54689f10ed2495c3b980df11ae3e344d88fb726a64da494190b71d36) (ReplayFast.packedGroup 6 0x1da4759876b185e258c8918c751f762b2472890d115be356c3b98191278227c476592331bd21d943b882ef151a2dbc92b90ab246e34ac73e80e701be4aa489789c71b9e4d2c923928f268e4d045738d95238a3ecc9978b5923b246e2695c7730ee20bbc0c892371af246e29e0c0fd0ee21dcc17793c11a563d2a8b2d07f1f8247146b492931f5e4aba997cae71b2a4714949932f1f8235a49578faf2492459460d90a69aa7354c7b78a831d0930266048c0d1ef9441e7c691071a4149265c492489f172e1c7c54faf970e49229e1ca832785377e5c78dde9f832e3c7e04f87971e3e1a6f4cde91f5d4a7e94f8faaa40b48147d64f799ef23aa29a8d3511d514d769ae8ad4a5ab4b548984cb999721db2650cca10ed9430e70490c29c3b38743b95137a26e1da2954d2a90ed14d169a2876ca00f401c9824c0f9812303a791cf230ee53fc66048ff09ca34e0c47687610ec644b446b87691d6639447c189b12702499c82989f09f0739443b48b8f1f06414c7284f839f061dcc3b6818d0ece1dc492b82ef246e35543b387730eda06343b882ef246e35e48dc4f8393e2235c7c6938311da1d843b1912d1ab235b44bb8f831eda3aa475989b1270231d47cd8fbb25821db45848767151a2dbc3b8876b15923abc9198fad18d6235c7c6938311da1d843b1912d1ab235b44bb8f831eda3aa475989b1270231d47cd8fbb258248cc7d689f10ee61db45848767151a2dbc3b88c2f0eca258c87690ab22b22b4c87282ef032247146848d2f01be271c68c8fcb233e36645ac920098d71dbc5ad8dc3234e3ee47e0938d1ad2271c9578c6b1f0a4a3c5c3915920f94e066ac89771f063db49c087669ca31d849c187630ed23acc46b88ed225a35644bb8f831eda1d9c9d489f1136239446c6915b24cd39463b887730ece1db43b4819105de48dc5c792571ca235543b6877303221dc417792371af246e2728c7670ee61db40c8877105de48dc92b8e5115be235c7c6938311da1d843b1912d1ab235b44bb8f831eda3aa43b393a913e24da47cd8fbb25822b249198faf0ed62a349d987710ee61db44d8819105de3acc5848b6f185e1d944b190ed21562a0c8ac8fd715a647146848d2f01be271c68c93091a8a3f249c38d9915e62bd48548fbd16b218c48b290a49ca31dbc8ec91b89aab039c02b91b91fd2303a7d0ca8d11ae3e3447687610ec644b46ac8d6d12ee3e0c7b68ea913e24da49d992331f422b2c8ac8c2f21d934be3b892370eda35e48dc4fbb9f3a3eea9c0d3811a5e448a6a2c97715be4ea457389f11a8a44c46848fc91aaa4e1c6cc8fbd16b23942833c22d05de06248339310a22b44548c252fb8ed61cc497d4ecb9362235c4b18d6313761d947658768a383025c8e04cb9a3b246e2789c51f1e2534e602a876c9ab3356469050bd8eda495c3b085830b1239149a24d8d93e23632789c4a1067a3c4a7aad06723714b0654692c09a0f1d9c4bb8d06a79739f406193cb1ea936366c690bca5c7271c75992e2a4af495c07e876924ae1dcc06f8d3909e232e473e8761209a1d941a0851f0df63ac42188d371ba236fc1bf8eef0ece340c74a93ad18aa445c6748e931bf63064748504d8eda32e4826876d183e1da492b877301be15fc69c8c51197239f4873873f0e1e3f140288762a1cf495c73e8769183e1dcc06f80e701ca32e469c876721ce3f7c5c78a79151a27c446b8f8d13623edc9a9936912ee441c81e8ea7273e35847d2877126e61dc43b087691972439c88692b8a6e72c249b94fdf811e15fc62882231fbe0a446e582870ee2488c39f8fc500a21d8a873cd3919721dbc8738c1f1d4e2a344f88a7911ae3e3492b877313624e7c6b08fa50ed2037c7db935326d24a0c94f876712ee441c81e938f15024ac465c87610ede4ae498f8b591cfa34e49548acb15a6319c7da90ad16de3ee473b92570ee61da465c87610ede4ae473e8d390ee243dc71a818d26ad39de5c78fc11ad24abc7c28b8725262c248e250e788821cfc351870f0caa439a69ccd391972307c3b0857f1cee1d9437d8e6d0eda495c73e87690ec239dc3b2851f0ee630cc71a86fb0afe0d0491c8d3919723d0431b8d1523861cbc3958dbb082617cc3bf873d0c8e407c0c88f5d23913d0692b87731cfa1da43b083851cee1d9428f80df09e63d047b48a79183e2a344f888d71f1a26c47db935326d24a0c4b08d63207a4e3c54092b11d4e4e7c6b08fa5253e32e46278e0f186638d41ca8c5720a22d6c69c8eb3138e03943b58acb031a2b4c8d7904f201a13943b3897716124ebc2b3870f221215fc111809d242a16dc714935504fe3c5409491b8a2132e3c88491db251e359c9cc8ce711dd39b66c98e6d0ed6474c83593afa21a1dc273bc76d1972413460f8ea7151a27c453c88d71f1a495c3b989b1273e35847d2876901be3edc9a9936920a22c2407380e5197234e473b93af171e364c2bf925f1d3645fc8e9906aa75f088c6c9857f0522025c7ef8287242a488c83593af216939de3b08769197239dc2799275277a1d8a85ac7671b961dc273bc76d1a72414465c8c4f1c1e1d8462b8e77216a2e3c60f89f10ed2495c3b980df11ae3e344d88fb726a64da456593950ed60b545ad8ea7151a29e49cf8d611f4a4a0c94f8eb3138e39f40c691af209e40343b3897724be3a6c9c78ad31e3e)) (q (ReplayFast.packedGroup 6 0x1dac1ac87610c6e1dac3b787311ca219549c1876d1c6e14b422487110ec20e2c87e8d7d08e635346748cb1195a32bc72692411c66314c3168cc119523b642de4e339c6238cc9738d8f198a1bf42918e411dd6334c8eb52e78eda1d8471892e7184a46e26bec76f0e62394432a87650a5a11243888761071631bc70a849d19c24014065808f1afa1bf46788ef523313ff646b8f8d13e24bd44b18d631a6235b463d93691d66271c3b0912d1ca233cc92b938311da411c93391e516121db43b58f391c6e1d9456f852d08921c441c58ac919ca0ebc25a83971ffa48a48488c431c2213ac39d84ef00ae36f470b8ce125763fac6f8829924e246c407280f91d2203d496290571e9236948978f63024e26c41688a8d24663ca45b691491ace0d64980907f03de468c9478b5b1f6a366c9a38fb919e24d249694feb8ec21dac1c58e510ede19548028feb227d36f62048dbca27f1dac3b787310caa33848028551227e18a47264dd79bae384493b52eb8eca495c14c84f10a5a394422487610716385424e92eb0196023c64f84a5185233c472583450a46380c771873721213ce63b0876b0c6e32f41ac8e510eda06443b2852d08921c443b0876b0716495c79c876f05324bdc84781ef03ea015402b91b11b4a4c94962931100e2025417592faa5ef1dac79c876f06b21d8472892f71b9a14b4653876d1ca2112438884711a9a3824674856324163b1407293a2994f378c7618ca72286313462385630cc242cc7c3926119a219143268f08997b478c3b052fb9b36490e77f8ef99df23bd61a28f26a28714b41ac8e511bc6327c3b091431c123bd466e4ec39ca21d848a18ec2a7934f24715924319b94bde3b091e30ec21dac31b876b25ea3ce45ad876f0ec239449c1852d25ee4bec3b68191161237342248cbd0eda39443888761071610246388c6f1c5e353436c8e46997b338465e847108da430a929c52d1ffa494c73e91dc9c8f158c82c4f3986b21d846e68e51261a38ac79c8d4d201e337297dc7610ed618dc72892f50ed61db40c8938316121d846e687650a5a0e2c97b92fb0ede2d6c65e847108da11cc6a690c31c5633a42b18e3119c2391c6389058a33b4d9c8ce8fc11ad24abc7d792491b862db4853508fa11e1db265ec7610a5a4bdc923835911ae3e344f889631ac634c46b68c7b26d23acc4e3912d11da411c93391e51ca233cc56f84490e221dac1c58ac918de385c65e8df1257638d44d891a71eba359c5b6928f22c94bee32a92fb231531be3b08409069a4404637849c9a471dbc5ac8e191a45423e0a5908ea5eb1db406f82f325ea01449c68e3d1c6a4af41ac8e510ede1d843b58e530ec21dac31b91029ca7394c37a933f1a8e11cc9998c87246a148c28e930ea5eb478c3b04e2f8412495c0a581910eca1d84794805500ae447c7178da525ea0d1404a92b69c8f082492b814b0532064479491b9223e01c49734f879f0e33726efd3671f5d3e1e715937c9b6b1d8428f8db498fb3a9c63e535d9d4e4d72969d2d315ce3e648e292931f5e3e1c6b48ddf1706391c8534e51a4ae39448f99018a2cb3ee49e191649dab044c174820f1da93cbe7978233237144563b48385226e39f488a5019a0321dc43b791bd24ad45966329164a03340649c187630ec21dac731876d1ece14b472887730ee2495c89e8769261a1cc4834906523ee179c67150658ec24e0c3b18e630ed23d9c3b590690a5a44f43b9877119c241948884ce38ed61cc40a5839b0a5a20446bd8ce306a63a3c94080551ba615447f48d5d19c241847f7843d26b5398e3b58761185e398a80cd1e30ec1398e731876c9a473ee46914e638ee239440a1877305de1dac0c882091cc6087476290191eba41248a482411e05398e3b8877305de39440a18191041207046b78ed91cc608cc11891b89cc74e0c72882090ee6064492b814b0ee20bbc8a88e631e92039c61c8d3f007a3a0498b90f89ecf495c3b88f670ede46f63b691d923793d9e3b08f670eca30bc3b54f678eda39443b887670ee6495c7b387670ed6495c3b68e5100ae023c0a587730ee21d841778f470322082488892b51e524c5c646805501de07bc7f88231210634b4617816702d230dc87f4f678ede3d9c6c44e518eda39443b88773214208b492b938b01ca3d52728c76d1ca21dc43b990a1045a398c072819122a20bbc8c18e3524ae32d43b98771045a1da407287610ed60e2c9c190d10322495c0aa82ef0ec60d642968c2f261a1d9404b90fb052a47048a482a71ba636e472d93a11d464c5c6b280ef185605a477e8f5b184e45ca65ac76f23b24e826dcc76127061dcc0c8925702aa373c3b183590a5a36e41cb8e2b196a33a48dc4e518eda1dc485087670ed61dcc92b876121f61d947c48c2f0edd42863b690a11ca231d407e903e98eb1dcc3b88d791cc608cc8dc50a18eda1dcc3b890a10ede0bbc92b91d91d8a015c74850a18eda1d843b993830ec61da43b58e5111ae3e3489688ed1ab235b47cd89b121423acc6178963224631d47dd8d5b15921dc48688adf151a2dbc92b8191278227c476592331bd22c2491b8d2b1cfa039c07280df255244bc4e38dcf260a491c947934726822b9c6ca91c51f664cbc65c8b589a571dcc3b88d791cc608cc8dc52379612235c7c6876127061d8c89688ed1ab235b47cd89b12142) (ReplayFast.packedGroup 6 0x4e1c8b851238eca394492b876d25ea47cc3b78e1916b2235c7c688ed0ec21d8c8968d591ada3e6c4b18f7913e24da47dd8ea7151a37cc56f8b091d6626c4891926727664a7c8d38d7916122d6497a8df315be495c3b691f31d4e235c7c688ed0ec21d8c8968d591ada3e6c4b18f7913e24da47dd8a8d1d66448c93393b3253e469c72893311e1e416497687630a5a495c3b691f306b239443b786550dea4ccc2bf870f030a1d8406f82f31f3a38fc87e8c9d224a37fc6f59098a5db271c803928f268e31f494c91c51a462db49768fe9181d35e63b3897721da3e84855934725324714691916f16da3f046b492af1f5e4d9c8cf8ae726ba4b8c06f8d791e5d4a9e728865524ae4bd43b69059030a4a1c66791b11d224a9c6d68ff2a3b347646c84c0f981e3a42689cd391a25405e3b784350ec2147c7288ef1202e3fe419e91009a27037c8d88d12a0b301543b64f9da3c61d82998c0570ed94c96114819726494bd697a93830ec54bd697a8edd0ed54bd63b592f50ece1d841c593311f3a1d9492b82990eda1dcc02b814b011e1d840c8820920b23b1484793171d4a015417582e503de447c6d2921900e23be477b4f9d8ed63e7488387631f263942883c0510ed94cc699892f50ece3e743b2876d0ed63acc46b8f8d12ee441c6b68f9b12c63e04855935113e24da47dd8a8d1d5e2c245648761225a4e0c47690ed1a0e4d849e193472466439490291c51a1247949c689c7136244c47e5919f257246728f2c76b1f3a3e4c7285331a7061d8a7cecf9d0ed64e0c76e87629f3b3e743b94ffd8eca42ac4b189f111ae26c49df4f9da5ea1d9c3b290ab11ae25dc8838f8d1ada258c7c093511f3627c49b48f9d1d663ff44e3933124ce47940478adf16121db43b0876b07162b2492b938303221d8c87693c31f323ad40a5820900ae423c6328ea5262e07bc88f8de900aa41fc3b6814b00aa06441049317211e1d9402b808f05de444476a8ed91ade3fa469380ef2272059c0b48efca0ff2db483f829920b236948d88ec51dc201c496282eb1c6a48646788ef51ded41fe3b0876b071639443b78b590caa1cc48d38d23238a41fc5798af50c621bd481a901a9f332b7c56492f50ece1d9485588d712ee441c7c68d6d12c63e049a88f9b13e24da47ce8eb31ffa271c998926723ca48cc6f48b09270643b49b08ae71f3247146848a8d0ec21d8c89688ed26b2467446b876b15924bd43b3897716123ff44e39257270623b43b08763225a2a3456f876d21da27c475991070eca42ac4b18f812662499c9b08ae71bbe0a649ac8f8d1ada4d447cd93691f3a47949198de91f3247146848191011e0e2c7288e190e62479c7e08d69255e3ebc9c3938916da3d7417789b1049249dc8988fe327963f2498553598eca42ac4b189f113624efa6efcadf15924bd43b387652156235c4bb91071f1a35b44b18f8126a23e6c4f893691f3a3acc7fe89c72662499c8f292331bd22c249c190ed26c22b9c7cc91c51a122a343b08763225a23b4728876f16b238648b78fc11ad226c495793bf1bbd3ff697a87670eca023c3b6810f1ffa015c9ac8101020e4c9c3b94ffd8ee62b7c56492f50ece1d9485588d712ee441c7c68d6d12c63e049a88f9b13e24da47ce8eb30eda26c4915926723ca48cc6f48e5116124e0c876805500ae4d845738f99238a34247fe532784121d9c087808f03220bcc99380551c86324c076807f1aed3ff606f938d1ffa45029dfcadf277e3f2475992d49ffb348c7f48b6ca5eb4bd49c18762a0b303940738da4a6c32a349b0519d8ede2d6c8ce4c7786a231dc82c52f58ee61dac97a8ffd1b6a39446cf84650e221d843b786550e62396437b918919563c4c8028e55245a17d48104ffd9ca24bd42968ffd210e3ce465e930d1a9a0d6497a852d1ca23ff43b58f391c6e421c3b08cbd261a375c3b684f108921c441c5849d193e38542f78f431cfa137c9e48ec505de3f6270ac76525ea14b472884490e223854047849d01963ff43b58f39210e1d8492b8cbd261a0a643b6838b2286015c02a8da500e2490a8a1c52d1ca21c44843876b22863b0c6268c471f0e334c32292ea9b6b39446cf84650ed61db46da8f370eda06443b0851f0a5a0e2c728925719ca0ebc1cb8c431c2249c40728057225e46c47949057223e0d646f1918508fa408a79bcf3722ee382466e8ce9195e4a9c76280e5237136d6728876d24a606446cf852d08921d843b5838b24ae373479b91771b6a31646eb91ff07e20f7c7c38c150c72423a6dac7611b9a39446cf876b1b6a33848bb90c29e6f478c3b05177a2ee1d826a6c76d1ca211c46a68e0919d232bc9538ec501ca46e2986c76b1ca21d843b7873108661a8c9868f3719ba35341a98e2b201d421e25a90869ffb1d848f187610ed618dc97a8e5119e63ce471b8ffd270635f465883591ca21db492992470eca495c46b8f8d13e2258c6b18d311ada31ec9b48eb3138e1d8489688ed208e499c8f28b0919e62b7c29684490e222b243b58c6f1c2a127470b8df119c2032c04792bb1362359c94793c318ca41fc8e28d09237a1d9492b82990ec21dac1c58e510caa1cc42a88cf11c9a0d1465b8f2719523bfc1248f5ca37b2d6c8b78fc11ad24abc7d79293237a2db2658c76d1ca211c46a68e0919d232bc9538ec501ca46e26bec76123c6))) (q (q (ReplayFast.packedGroup 6 0x36cc97a87650eda495c6ba82b10ed24ea46d48091032205543b0876b225a4b6c3b792c5024e015c748904325e23b826d9d3830ec64a3497a8e510dba481a946d28d27521da2946d28d25ea36cc04e92570ec21db40aa8f4d1a724d1402b8e2520ce1dbc14792cf025e0b547b292db036e3a7a833d2f50eda495c0aa8d3900ae38940c890670ed2346c728870f270607c4751876123c61d840c893790ed2147c3b18e511c3619549809061190246cc67485631d224c446ec916924164b2c26e8c889e9b4a3476ec76b27061d8c76e87689b53495c97a8155051636a2946cdb325ea1db492b8765251a48fc02b8f4ca51b495c6d9876d25ea1d9487d809d270606440aa8e510ec21c3c94681f11a724d147d191e300ae3a8c10582051c4a35d415193791e464b3490c87692086040c73e8e911dfe04947f98f6925b606d49688d051e221dbc71a930123514a3697a92570eca0a546d9809d0eda06440aa87610ed644b43b78223259e340409392c505620a8c02b8e9120864bc47704c1181be30449468e22a25b1da497a876d15921dac8968237047246e2896d2f524ae1d94728876d0e1e235c9c188ed0ec21d8c8968d5912c63c3c85590fb16da27c40c88d7522a24b6c4e38eb32602499c7c68127048e3b8407291b89f1b2b7c46b8f8d11da1d843b1912d1ab235b47cd89631ef227c49b48fbb246637a46e9873107164bd472886551c322a3404e8b0916b246dc8d38fb919e225dc876936115ce36547fe91c526ce429c66f4cf1a5ea495c3b282950eda05543b080af0a5a33c40b48f2923c64c4a6d9d3831b664bd4817876f0446495c147876d032205543b08765012e470475d908f264a30848a982af00ae46e476d8e9100e205a486692b31da13aee92b876d2706064475d81f126f93aee92b93830ec61d9c1ac92f5205e1dbc111876d0eca025c72881550e221da40c887610ed60e2c6809151089214b49038ebb0d8e1b5c36f8ee926fa494c71a8e6b18f24d5c7a98cc9270a13a2929d2f50446495c3b687650dbe4e0c3b1819122a214b4728844924a64b146e98359012e1c4414781ef03ea05a47108cf11a9a366c97c84b5072e33f496384ea9b6739446d98762a6fb4bd43b18e51240e1b7c3b392570eda05543b08f291d464df2817d3830ec640bc6d98e50a05f495c3b0876d25ea1d9481791f3211e1dac02a80571c4a47040b592daa05f1d9c92b93830ec61db40c892f502aa39443b0902f03e24d1475190bd26f940be3b5902f0ed21cc43b0838b1ca2195492b93830ec61d9c1ac92f50eda05543b28711032208b46f3935722a2470473e914923e211246e7852d1ba6091c36386df200a4bf4779868118ed40be5b687690e621d841c58ac924ae4e0c3b1876706b2235c7c688ed225a35646b68f9b12c63de44f893691f762a3472892f50eda05543b28711012e0a5470c8975205e06445848adf13623b2c8908de92282271c75984491b9e14b498093051d763ea46b592f925aa4d846788fcb1f9236549df93b1270e34247de8f8b1ad24abc7448b83214e2d64111816d1a014df69be8e44a2834bd406f9141180e08dc8dc52f5a5ea1da2847c76d0322423a97ad3a925e9302e60580e51c39320625a8c80a15742ac4d8922aa5eb4e0c3b992f524ae47cc97a9257266604bc3b6818d03e24cc43b08763224639448e991bb1bb63ccc6728dcd250e333c8d885e5277606ec9684f338ace1c3c622873f1c123cca8ddd2570ec241a481081d125a1376e16a818d1ca2495c6ed91bb04c63022999d2f524ae47cc728876f0dea1954999925722461d8c3b091d31d4e15fc9b2858d0b26163c77986a31ff238c41c291e31c593a9e3b091e326f1448e9c187730ec2495c3b692f523e61d8c8918e1b1dba15fc728870f030a07c49988ea71e76368c877858f1bfa36b42b18c0923663a4467292869d4f1db43b191231dba2b2c3b0925725ea47cc72886fb0a3e15fc75388d71f1a23b48968d591ada3e6c54681851be62b7c5848eb313e21dbc5ac8e190caa10d4939933312ee487c9b48fbb2576469c8238b0916b21d8c8918edd15964bd46f98adf11ae3e344768761225a35646b68f9b0eda0614728925723e61c3c2bf86fb0ede10d490f89f126d23eec95d91a724e625dc817865526664c846d9851f215611e46838f0d1e2e48cc6709299238a4454689504792c2411c3b784351ca2195437d87610a3e495c06f82f31c7e478c7f2901d202d411e4e3904724ce48cc94c91c51a4645bc5b68fc1222a35a44d88c5d255e4b8c6a98faf26ba34ea689cb6d1a45448e3b9896325ea1db492b93312246344c8ec8b6d200e4bd46f98adf24ae1db48f98ea711ae3e3447687610ec644b46ac8d6d1f36258c7bc89f126d23eec5468eb30eca4cc48918d13138e411c93393b3253e47645b68e5116123864953876712ee43b4855934713623e8496a929926ba45c2803c9b116124bd46f98adf24ae1db48f98ea711ae3e3447687610ec644b46ac8d6d1f363de44f893691f762a3475989c7208e499c9d9929f16b6469c7878e51200e4a3c9a38c7d253247148ce9293233e3ef45738fc126c24d746b48acb255e0e2c31b8faf16fe2e0496482770d5a1ac47ab8ced24a643ac4bb92e29eaf15fc728870f0ec23d5c6c9864d0c8a4ba49e75171a38a2b9c684919f1f72) (ReplayFast.packedGroup 4 0x4b6c09281ad1d22473a608c767182233ca9ded3bd0ee61d8497a938d013a495c6e68c990ede1db43b58c2f0eca48fc11b8239237137363b6938d0ec61dac6e68db30bca178c3b492f51ca2495c6228d7b1c12386c77290fb0ec937363b1876d24ae4bd40aa938d0ed21dac6e68f891b66192472890690ec137363b0876b0ede373472887611b661dac3b487630c924bd49c69257052a43cc8344dcd985e1d92834d0691b9a3cca9c6cdb30ec61db43b38e510ed233cc9c68e7f0ed14e369c6876e9cff39446d987630ece33cc3b980df25ea1db438b85671cfe451c6038237237136ce6d987729d7f39443b786550ed210d43b08ebf197e3bc41c28ff69e7f1d8c72887610a621cec79f4db39b664a343b6925725ea47cc0c8876b0ed21d846ea805500ae1d8c7129151240e1d94617876f222636d43b35207a5ea495c728923f0dba481a6d9d2f50eda36cc11b8239237136ce3b6819124ae4bd46d981551dba4d1402b90670ede3d9460581bd2301386e72887611c3646ca6d9cdb325ea1db411b8239237136ce97a928d0da636cc3b493a924ae4e0c7288765052a1db40aa80910e1e06443b091511b5235d4158912d03e24d147d18f2300ae3a8c10292cd2432410c73e8e91024a3fcc8a481b51a5239cc68292891c6a39e47059060a25b)) (q (ReplayFast.packedGroup 3 0x147c02b80551c4a1dbc72886f70e1e36cc2b386551d7e38d463c8ee11e9244dc7488ca9024a098c78d50538eda4ef492b92f500ae015471281f102aa06347948db320a6436c3b187691ca21d9414a809723823104911902705663a646085223a5ea1db49de925700ae015471287652382488c728876f02aa19540f8818d1e52396c3b091e321b61d8c3b48db30ace4df49bc90fb22d2376460e8f3f19521a7c34e84dd226e408431092e89a731dcc9de925725ea1db40aa8d3900ae38943b0818d1d3a38743b08c2f0edd387670e812f01f2340274ec7650ee64bd404b9257052a4ef43b68d390ec2063402b8e251d3a) (ReplayFast.packedGroup 1 0x97a80490ed94bd63b992f51e524ef492b82d51a7236cc3b6815519413ca63b48761277a495c3b681f125ea05540c68f291cb6478c86d937920a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408000400a000008000000000000004000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408000400a000008000000000000004000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408000400a000008000000000000004000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 122, 183, 205, 207, 218, 235, 242] 0x408000400a000008000000000000004000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
